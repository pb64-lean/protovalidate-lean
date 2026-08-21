package leanvalidate

import (
	"fmt"
	"sort"
	"strings"

	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/petersonbill64/protovalidate-lean/celtolean"
)

const (
	principalBaseModule  = "Pb64Authz.principal"
	principalValidModule = "Pb64AuthzValid.principal"
	principalValidType   = "_root_.pb64.authz.v1.Valid.Principal"
)

type methodPlan struct {
	method      *protogen.Method
	auth        *methodAuthorization
	inputType   string
	inputBase   string
	inputValid  string // empty when no validated variant is needed
	outputType  string
	serviceName string
}

type servicePlan struct {
	service *protogen.Service
	methods []*methodPlan
}

// messagesRequiringValidation computes every validated structural edge the
// request would acquire if all reachable protos had corresponding
// protovalidate targets. This is deliberately independent of cfg.DepModules:
// protected methods must fail closed when any required valid_deps edge is
// missing, rather than silently embedding a Base child or changing the root
// handler input back to Base.
func messagesRequiringValidation(root *protogen.Message) (map[protoreflect.FullName]*msgInfo, error) {
	infos := map[protoreflect.FullName]*msgInfo{}
	allPaths := map[string]bool{}
	var visit func(*protogen.Message) error
	visit = func(message *protogen.Message) error {
		if message == nil || infos[message.Desc.FullName()] != nil {
			return nil
		}
		info, err := newMsgInfo(message)
		if err != nil {
			return fmt.Errorf("message %s: %w", message.Desc.FullName(), err)
		}
		infos[message.Desc.FullName()] = info
		allPaths[message.Desc.ParentFile().Path()] = true
		for _, field := range message.Fields {
			if field.Desc.IsMap() || field.Message == nil {
				continue
			}
			// Match validFieldEdge: a constrained singular message field refines
			// the base message itself; its nested message does not force a
			// validated structural edge. Repeated messages always do.
			if !field.Desc.IsList() && len(info.fieldRules[string(field.Desc.Name())].rules) > 0 {
				continue
			}
			if err := visit(field.Message); err != nil {
				return err
			}
		}
		return nil
	}
	if err := visit(root); err != nil {
		return nil, err
	}
	resolveNeedsValid(infos, allPaths)
	required := map[protoreflect.FullName]*msgInfo{}
	for name, info := range infos {
		if info.needsValid {
			required[name] = info
		}
	}
	return required, nil
}

func planAuthorizedServices(f *protogen.File, cfg Config, msgs map[protoreflect.FullName]*msgInfo,
	covered map[string]bool, principal *protogen.Message) ([]*servicePlan, error) {
	var plans []*servicePlan
	for _, service := range f.Services {
		authByMethod := map[*protogen.Method]*methodAuthorization{}
		hasProtected := false
		for _, method := range service.Methods {
			auth, err := parseMethodAuthorization(method)
			if err != nil {
				return nil, fmt.Errorf("method %s: %w", method.Desc.FullName(), err)
			}
			if auth == nil {
				continue
			}
			if !cfg.GenerateGRPC {
				return nil, fmt.Errorf("method %s uses pb64.authz.v1.method; generate this target with lean_protovalidate_grpc_library", method.Desc.FullName())
			}
			if method.Desc.IsStreamingClient() {
				shape := "client-streaming"
				if method.Desc.IsStreamingServer() {
					shape = "bidirectional-streaming"
				}
				return nil, fmt.Errorf("method %s: method authorization v1 supports one inbound request (unary or server-streaming), not %s RPCs", method.Desc.FullName(), shape)
			}
			if principal == nil {
				return nil, fmt.Errorf("method %s: descriptor %s is unavailable; import pb64/authz/v1/annotations.proto and depend on @protovalidate_lean//proto/pb64/authz/v1:annotations_proto", method.Desc.FullName(), principalFullName)
			}
			authByMethod[method] = auth
			hasProtected = true
		}
		if !hasProtected {
			continue
		}
		sp := &servicePlan{service: service}
		for _, method := range service.Methods {
			inputBase := baseQualified(method.Input.Desc.FullName())
			inputType := inputBase
			inputValid := ""
			if authByMethod[method] != nil {
				required, err := messagesRequiringValidation(method.Input)
				if err != nil {
					return nil, fmt.Errorf("method %s input validation: %w", method.Desc.FullName(), err)
				}
				missingSet := map[string]bool{}
				for _, info := range required {
					path := info.msg.Desc.ParentFile().Path()
					if !covered[path] {
						missingSet[path] = true
					}
				}
				if len(missingSet) > 0 {
					missing := make([]string, 0, len(missingSet))
					for path := range missingSet {
						missing = append(missing, path)
					}
					sort.Strings(missing)
					return nil, fmt.Errorf("method %s: protected input %s requires validated Lean types from uncovered proto path(s) %s; add their lean_protovalidate_library targets to valid_deps (and ensure those targets cover their own constrained imports)", method.Desc.FullName(), method.Input.Desc.FullName(), strings.Join(missing, ", "))
				}
				if required[method.Input.Desc.FullName()] != nil {
					if mi := msgs[method.Input.Desc.FullName()]; mi == nil || !mi.needsValid {
						return nil, fmt.Errorf("method %s: protected input %s requires validation but its covered valid target did not provide a validated Lean type", method.Desc.FullName(), method.Input.Desc.FullName())
					}
				}
			}
			if mi := msgs[method.Input.Desc.FullName()]; mi != nil && mi.needsValid &&
				covered[method.Input.Desc.ParentFile().Path()] {
				inputValid = validQualified(method.Input)
				inputType = inputValid
			}
			sp.methods = append(sp.methods, &methodPlan{
				method:      method,
				auth:        authByMethod[method],
				inputType:   inputType,
				inputBase:   inputBase,
				inputValid:  inputValid,
				outputType:  baseQualified(method.Output.Desc.FullName()),
				serviceName: baseQualified(service.Desc.FullName()),
			})
		}
		plans = append(plans, sp)
	}
	return plans, nil
}

func methodLocalName(m *protogen.Method, suffix string) string {
	return celtolean.LeanIdent(string(m.Desc.Name()) + suffix)
}

func handlerFieldName(m *protogen.Method) string {
	return celtolean.LeanIdent("handle" + string(m.Desc.Name()))
}

func (fg *fileGen) emitAuthorizedServices(w *strings.Builder, plans []*servicePlan,
	principal *protogen.Message) error {
	for _, service := range plans {
		if err := fg.emitAuthorizedService(w, service, principal); err != nil {
			return err
		}
	}
	return nil
}

func (fg *fileGen) emitAuthorizedService(w *strings.Builder, sp *servicePlan,
	principal *protogen.Message) error {
	serviceName := celtolean.LeanIdent(string(sp.service.Desc.Name()))

	for _, mp := range sp.methods {
		if mp.auth == nil {
			continue
		}
		if err := fg.emitMethodPolicy(w, serviceName, mp, principal); err != nil {
			return fmt.Errorf("method %s: %w", mp.method.Desc.FullName(), err)
		}
	}

	fmt.Fprintf(w, "/-- Proof-carrying server API for `%s`. Protected methods consume generated\n", sp.service.Desc.FullName())
	fmt.Fprintf(w, "calls that only `register` can construct after authentication and policy validation. -/\n")
	fmt.Fprintf(w, "structure %s where\n", serviceName)
	for _, mp := range sp.methods {
		handler := handlerFieldName(mp.method)
		input := mp.inputType
		if mp.auth != nil {
			input = serviceName + "." + methodLocalName(mp.method, "Call")
		}
		switch {
		case mp.method.Desc.IsStreamingClient() && mp.method.Desc.IsStreamingServer():
			fmt.Fprintf(w, "  %s : Grpc.TypedBidirectionalStreamingStreamHandler %s %s\n", handler, input, mp.outputType)
		case mp.method.Desc.IsStreamingClient():
			fmt.Fprintf(w, "  %s : Grpc.TypedClientStreamingStreamHandler %s %s\n", handler, input, mp.outputType)
		case mp.method.Desc.IsStreamingServer():
			fmt.Fprintf(w, "  %s : Grpc.TypedServerStreamingStreamHandler %s %s\n", handler, input, mp.outputType)
		default:
			fmt.Fprintf(w, "  %s : Grpc.TypedUnaryHandler %s %s\n", handler, input, mp.outputType)
		}
	}
	fmt.Fprintf(w, "\nnamespace %s\n\n", serviceName)
	fmt.Fprintf(w, "/-- Atomically register the validated service after preflighting every RPC path.\n")
	fmt.Fprintf(w, "Authentication is resolved from headers before the request body; request rules then map\n")
	fmt.Fprintf(w, "to INVALID_ARGUMENT and method rules to PERMISSION_DENIED. -/\n")
	fmt.Fprintf(w, "def register (registry : Grpc.Registry)\n")
	fmt.Fprintf(w, "    (authenticator : Grpc.RequestAuthenticator %s)\n", principalValidType)
	fmt.Fprintf(w, "    (service : %s) : Except Grpc.DuplicateMethod Grpc.Registry := do\n", serviceName)
	fmt.Fprintf(w, "  let registry ← registry.ensureMethodsAvailable #[\n")
	for i, mp := range sp.methods {
		comma := ","
		if i == len(sp.methods)-1 {
			comma = ""
		}
		fmt.Fprintf(w, "    %s.%s%s\n", mp.serviceName, methodLocalName(mp.method, "Method"), comma)
	}
	fmt.Fprintf(w, "  ]\n")
	fmt.Fprintf(w, "  pure <| registry\n")
	for _, mp := range sp.methods {
		if err := fg.emitRegistration(w, serviceName, mp); err != nil {
			return err
		}
	}
	fmt.Fprintf(w, "\nend %s\n\n", serviceName)
	return nil
}

func (fg *fileGen) emitMethodPolicy(w *strings.Builder, serviceName string, mp *methodPlan,
	principal *protogen.Message) error {
	policyName := serviceName + "." + methodLocalName(mp.method, "Policy")
	callName := serviceName + "." + methodLocalName(mp.method, "Call")
	checkName := serviceName + "." + methodLocalName(mp.method, "CheckPolicy")
	validateName := serviceName + "." + methodLocalName(mp.method, "ValidatePolicy")

	type translatedRule struct {
		rule authorizationRule
		name string
		lean string
	}
	var translated []translatedRule
	fieldNames := map[string]bool{
		// Structure-generated declarations and the two dependent parameters
		// must not be shadowed by user-controlled rule IDs.
		"mk": true, "rec": true, "recOn": true, "casesOn": true,
		"noConfusion": true, "noConfusionType": true,
		"principal": true, "request": true,
	}
	for i, rule := range mp.auth.rules {
		free, err := celtolean.FreeIdents(rule.expression)
		if err != nil {
			return fmt.Errorf("CEL constraint %q: %w", rule.id, err)
		}
		if free["now"] {
			return fmt.Errorf("CEL constraint %q: `now` is not permitted in method authorization; policies must be stable for the authenticated call", rule.id)
		}
		delete(free, "now")
		if len(free) > 0 {
			names := make([]string, 0, len(free))
			for name := range free {
				names = append(names, name)
			}
			sort.Strings(names)
			return fmt.Errorf("CEL constraint %q: free identifier(s) %s are not permitted in method authorization; access data through this.principal or this.request", rule.id, strings.Join(names, ", "))
		}
		principalText := "principal.toBase"
		requestText := "request"
		if mp.inputValid != "" {
			requestText += ".toBase"
		}
		attrs, err := pathAttrsForAuthorization(principal.Desc, mp.method.Input.Desc, rule.expression)
		if err != nil {
			return fmt.Errorf("CEL constraint %q: %w", rule.id, err)
		}
		pathFields, err := pathFieldsForAuthorization(
			principal.Desc, mp.method.Input.Desc, principalText, requestText, rule.expression)
		if err != nil {
			return fmt.Errorf("CEL constraint %q: %w", rule.id, err)
		}
		res, err := fg.translate(rule.expression, celtolean.Options{
			ThisFields: map[string]celtolean.ThisField{
				"principal": {Text: principalText, Has: "true"},
				"request":   {Text: requestText, Has: "true"},
			},
			PathFields: pathFields,
			PathAttrs:  attrs,
		})
		if err != nil {
			return fmt.Errorf("CEL constraint %q: %w", rule.id, err)
		}
		translated = append(translated, translatedRule{
			rule: rule,
			name: celtolean.LeanIdent(uniqueName(sanitizeRuleID(rule.id, i), fieldNames)),
			lean: res.Lean,
		})
	}

	if len(translated) == 0 {
		fmt.Fprintf(w, "/-- Authentication-only policy for `%s`. -/\n", mp.method.Desc.FullName())
		fmt.Fprintf(w, "abbrev %s (_principal : %s) (_request : %s) : Prop := True\n\n",
			policyName, principalValidType, mp.inputType)
	} else {
		fmt.Fprintf(w, "/-- Authorization policy for `%s`, translated from its method CEL constraints. -/\n", mp.method.Desc.FullName())
		fmt.Fprintf(w, "structure %s (principal : %s) (request : %s) : Prop where\n",
			policyName, principalValidType, mp.inputType)
		for _, tr := range translated {
			message := tr.rule.message
			if message == "" {
				message = tr.rule.expression
			}
			fmt.Fprintf(w, "  /-- %s (%s) -/\n", docText(message), docText(tr.rule.id))
			fmt.Fprintf(w, "  %s : %s\n", tr.name, tr.lean)
		}
		fmt.Fprintln(w)
	}

	fmt.Fprintf(w, "/-- Decide the method policy, preserving the first failing annotation as a violation. -/\n")
	fmt.Fprintf(w, "def %s (principal : %s) (request : %s) :\n", checkName, principalValidType, mp.inputType)
	fmt.Fprintf(w, "    %s.Decision (%s principal request) :=\n", runtimeNS, policyName)
	if len(translated) == 0 {
		fmt.Fprintf(w, "  .ok True.intro\n\n")
	} else {
		for i, tr := range translated {
			fmt.Fprintf(w, "%sif h%d : %s then\n", strings.Repeat("  ", i+1), i, tr.lean)
		}
		hyps := make([]string, len(translated))
		for i := range translated {
			hyps[i] = fmt.Sprintf("h%d", i)
		}
		fmt.Fprintf(w, "%s.ok ⟨%s⟩\n", strings.Repeat("  ", len(translated)+1), strings.Join(hyps, ", "))
		for i := len(translated) - 1; i >= 0; i-- {
			tr := translated[i]
			message := tr.rule.message
			if message == "" {
				message = tr.rule.expression
			}
			violation := violationLit("", tr.rule.id, message)
			fmt.Fprintf(w, "%selse .fail (fun hp => h%d hp.%s) %s\n",
				strings.Repeat("  ", i+1), i, tr.name, violation)
		}
		fmt.Fprintln(w)
	}

	fmt.Fprintf(w, "/-- Except view of `%s`. -/\n", checkName)
	fmt.Fprintf(w, "def %s (principal : %s) (request : %s) :\n", validateName, principalValidType, mp.inputType)
	fmt.Fprintf(w, "    Except %s.Violation (%s.Authz.Evidence (%s principal request)) :=\n", runtimeNS, runtimeNS, policyName)
	fmt.Fprintf(w, "  (%s principal request).toExcept %s.Authz.Evidence.mk\n\n", checkName, runtimeNS)
	fmt.Fprintf(w, "theorem %s_sound {principal request evidence}\n", validateName)
	fmt.Fprintf(w, "    (h : %s principal request = Except.ok evidence) : %s principal request :=\n", validateName, policyName)
	fmt.Fprintf(w, "  %s.Decision.pred_of_toExcept_ok h\n\n", runtimeNS)
	fmt.Fprintf(w, "theorem %s_complete {principal request} (h : %s principal request) :\n", validateName, policyName)
	fmt.Fprintf(w, "    (%s principal request).isOk :=\n", validateName)
	fmt.Fprintf(w, "  %s.Decision.toExcept_isOk h\n\n", runtimeNS)

	fmt.Fprintf(w, "/-- Authenticated, request-validated, authorization-proved call for `%s`. -/\n", mp.method.Desc.FullName())
	fmt.Fprintf(w, "structure %s where\n", callName)
	fmt.Fprintf(w, "  private mk ::\n")
	fmt.Fprintf(w, "  principal : %s\n", principalValidType)
	fmt.Fprintf(w, "  request : %s\n", mp.inputType)
	fmt.Fprintf(w, "  policy : %s principal request\n\n", policyName)
	return nil
}

func (fg *fileGen) emitRegistration(w *strings.Builder, serviceName string, mp *methodPlan) error {
	methodDef := mp.serviceName + "." + methodLocalName(mp.method, "Method")
	handler := "service." + handlerFieldName(mp.method)
	register := "registerUnaryCodec"
	if mp.method.Desc.IsStreamingServer() {
		register = "registerServerStreamingStreamCodec"
	}
	if mp.method.Desc.IsStreamingClient() {
		if mp.method.Desc.IsStreamingServer() {
			register = "registerBidirectionalStreamingStreamCodec"
		} else {
			register = "registerClientStreamingStreamCodec"
		}
	}
	if mp.auth != nil {
		register = "registerAuthenticated" + strings.TrimPrefix(register, "register")
		fmt.Fprintf(w, "    |>.%s %s authenticator %s.decode %s.encode\n", register, methodDef, mp.inputBase, mp.outputType)
		fmt.Fprintf(w, "      (fun authenticated request => do\n")
	} else {
		fmt.Fprintf(w, "    |>.%s %s %s.decode %s.encode\n", register, methodDef, mp.inputBase, mp.outputType)
		fmt.Fprintf(w, "      (fun request => do\n")
	}
	if mp.inputValid != "" {
		if mp.method.Desc.IsStreamingClient() {
			fmt.Fprintf(w, "        let request := request.mapM (%s.Authz.validateRequest %s.validate)\n", runtimeNS, mp.inputValid)
		} else {
			fmt.Fprintf(w, "        let request ← %s.Authz.validateRequest %s.validate request\n", runtimeNS, mp.inputValid)
		}
	}
	if mp.auth != nil {
		checkName := serviceName + "." + methodLocalName(mp.method, "CheckPolicy")
		callName := serviceName + "." + methodLocalName(mp.method, "Call")
		fmt.Fprintf(w, "        let principal := authenticated.value\n")
		fmt.Fprintf(w, "        let call ← %s.Authz.authorize (%s principal request)\n", runtimeNS, checkName)
		fmt.Fprintf(w, "          (fun policy => %s.mk principal request policy)\n", callName)
		fmt.Fprintf(w, "        %s call)\n", handler)
	} else {
		fmt.Fprintf(w, "        %s request)\n", handler)
	}
	return nil
}
