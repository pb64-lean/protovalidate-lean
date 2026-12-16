package celtolean

import (
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/types"
)

// Keep a chain of message fields together, leaving indexing and map
// selection to the receiver's lookup guards. A computed map can carry its
// values' descriptor views, so inspect the receiver before using a view.
// Count only dyn calls between fields in the chain. Wrappers around the
// receiver are evaluated by its own certificate.
func (t *translator) selectionPath(field ast.Expr, presence bool) ([]ast.Expr, int) {
	path := []ast.Expr{field}
	dynDepth := 0
	for {
		parent, depth := unwrapDynDepth(field.AsSelect().Operand())
		if parent.Kind() != ast.SelectKind {
			break
		}
		operand := parent.AsSelect().Operand()
		if t.origins[operand.ID()].key != nil || t.exprTypes[operand.ID()].key != nil {
			break
		}
		if presence {
			typ := t.originType(t.origins[parent.ID()])
			if !typ.isMessage() || typ.view == nil || t.isThisField(parent.AsSelect()) {
				break
			}
			key, direct := t.pathOf(parent)
			if _, mapped := t.pathFields[key]; direct && mapped {
				break
			}
		}
		path = append(path, parent)
		dynDepth += depth
		field = parent
	}
	slices.Reverse(path)
	return path, dynDepth
}

// Both the executable predicate and hasPath certificate inspect storage.
// A missing ancestor makes presence false without constructing a default.
func (t *translator) presenceText(receiver string, path []ast.Expr) string {
	field := path[0]
	name := field.AsSelect().FieldName()
	view := t.originType(t.origins[field.ID()]).view
	if len(path) == 1 {
		return view.presence(receiver, name)
	}
	parent := freshName("parent", t.ambient)
	inner := t.presenceText(parent, path[1:])
	if view.Oneof != "" {
		return "(match " + receiver + "." + leanIdent(view.Oneof) + " with | some (." + ProtoFieldIdent(name) + " " + parent + ") => " + inner + " | _ => false)"
	}
	return "(match " + receiver + "." + ProtoFieldIdent(name) + " with | none => false | some " + parent + " => " + inner + ")"
}

// function translates CEL standard-library and protovalidate-extension calls.
// Macros (all/exists/exists_one/map/filter/has) arrive here as plain calls
// because the parser runs without macro expansion.
func (t *translator) function(c ast.CallExpr) (piece, error) {
	fn := c.FunctionName()
	args := c.Args()

	// Comprehension macros: receiver.all(v, p) etc.
	switch fn {
	case "all", "exists", "exists_one", "existsOne", "map", "filter":
		if c.IsMemberFunction() {
			return t.macro(fn, c)
		}
	}

	// has(m.field): field presence.
	if fn == "has" && !c.IsMemberFunction() && len(args) == 1 {
		if args[0].Kind() != ast.SelectKind {
			return piece{}, fmt.Errorf("has() requires a field selection argument")
		}
		sel := args[0].AsSelect()
		if path, onPath := t.pathOf(args[0]); onPath {
			if ref, ok := t.pathFields[path]; ok {
				if ref.Has == "" {
					return piece{}, fmt.Errorf("has(this.%s) is not supported for this field", path)
				}
				text := ref.Has
				if strings.ContainsRune(text, ' ') {
					text = "(" + text + ")"
				}
				return piece{text: text, prec: precAtom, kind: kBool}, nil
			}
		}
		if t.isThisField(sel) {
			// Message-field mode: the caller supplied the field's exact
			// presence semantics (Option, non-default, non-empty, oneof case).
			ref, ok := t.thisFields[sel.FieldName()]
			if !ok {
				return piece{}, fmt.Errorf("message rule references unknown field %q", sel.FieldName())
			}
			if ref.Has == "" {
				return piece{}, fmt.Errorf("has(this.%s) is not supported for this field", sel.FieldName())
			}
			text := ref.Has
			if strings.ContainsRune(text, ' ') {
				text = "(" + text + ")"
			}
			return piece{text: text, prec: precAtom, kind: kBool}, nil
		}
		// Project from the actual receiver, preserving any lookup guards.
		// Only descriptor-free translations need the generated has_ helper.
		typ := t.originType(t.origins[args[0].ID()])
		path := []ast.Expr{args[0]}
		if typ.view != nil {
			path, _ = t.selectionPath(args[0], true)
		}
		op, err := t.selectOperand(path[0].AsSelect())
		if err != nil {
			return piece{}, err
		}
		if op.key != nil {
			// has(m.key) on a map: CEL presence of the key.
			text := "(" + op.at(precApp+1) + "[" + leanString(sel.FieldName()) + "]?).isSome"
			return piece{text: text, prec: precAtom, kind: kBool, guards: op.guards}, nil
		}
		if typ.view != nil {
			return piece{text: t.presenceText(op.at(precApp+1), path), prec: precAtom, kind: kBool, guards: op.guards}, nil
		}
		if t.comparingNull && typ.carrier() == "" {
			return piece{}, fmt.Errorf("unsupported: unresolved field in has()")
		}
		text := op.at(precApp+1) + "." + leanIdent("has_"+protoFieldName(sel.FieldName()))
		return piece{text: text, prec: precAtom, kind: kBool, guards: op.guards}, nil
	}

	// Normalize receiver style: size(e) ≡ e.size(), matches(s, re) ≡ s.matches(re),
	// and the global unary functions (type conversions etc.) all take their
	// sole argument as the receiver.
	globalUnary := map[string]bool{
		"size": true, "int": true, "uint": true, "double": true, "bool": true,
		"string": true, "bytes": true, "timestamp": true, "duration": true,
	}
	recvExpr, restArgs := ast.Expr(nil), args
	if c.IsMemberFunction() {
		recvExpr = c.Target()
	} else if (globalUnary[fn] && len(args) == 1) || (fn == "matches" && len(args) == 2) {
		recvExpr, restArgs = args[0], args[1:]
	}
	if recvExpr == nil {
		return piece{}, t.unsupported(fn)
	}
	recv, err := t.expr(recvExpr)
	if err != nil {
		return piece{}, err
	}
	recv = t.boolify(recv)
	rest := make([]piece, len(restArgs))
	for i, a := range restArgs {
		if rest[i], err = t.expr(a); err != nil {
			return piece{}, err
		}
		// Ordinary calls are strict. Preserve the definedness guard when a
		// Boolean argument is materialized, before selecting an overload.
		rest[i] = t.boolify(rest[i])
	}
	if t.comparingNull && !t.validCallOperands(fn, recv, rest) {
		return piece{}, fmt.Errorf("no matching overload for CEL %s() in a null comparison", fn)
	}

	allGuards := func() []guard {
		out := append([]guard{}, recv.guards...)
		for _, a := range rest {
			out = append(out, a.guards...)
		}
		return out
	}
	proj := func(field string, k kind) piece {
		return piece{text: recv.at(precApp+1) + "." + field, prec: precAtom, kind: k, guards: allGuards()}
	}
	dotApp := func(field string, k kind, args ...piece) piece {
		parts := []string{recv.at(precApp+1) + "." + field}
		for _, a := range args {
			parts = append(parts, a.at(precApp+1))
		}
		return piece{text: strings.Join(parts, " "), prec: precApp, kind: k, guards: allGuards()}
	}
	// The format helpers take an Int version or sign. Bare literals infer
	// Int directly. Convert fixed-width values only after CEL evaluation.
	formatApp := func(field string) piece {
		if len(rest) > 0 && (rest[0].dom == domI64 || rest[0].dom == domI32) {
			rest[0].text, rest[0].prec = rest[0].at(precApp+1)+".toInt", precAtom
		}
		return dotApp(field, kBool, rest...)
	}
	celApp := func(name string, k kind, args ...piece) piece {
		parts := []string{"Cel." + name, recv.at(precApp + 1)}
		for _, a := range args {
			parts = append(parts, a.at(precApp+1))
		}
		return piece{text: strings.Join(parts, " "), prec: precApp, kind: k, guards: allGuards()}
	}

	// Overloaded conversions need the source numeral's CEL type for both
	// the validity check and the conversion. Lean otherwise defaults to Nat.
	switch fn {
	case "int", "uint", "double", "string":
		recv = t.numericValue(recv)
		if t.exprTypes != nil {
			t.exprTypes[recvExpr.ID()] = recv.valueType
		}
	}

	switch {
	// -- CEL standard library ------------------------------------------------
	case fn == "size" && len(rest) == 0:
		// Uniform `.size` via dot notation; Protovalidate.Cel supplies
		// String.size and List.size, core covers Array/ByteArray/HashMap.
		p := proj("size", kTerm)
		p.guards = append(p.guards, t.newGuard(p.at(precCmp+1)+" < 9223372036854775808"))
		p.sizeTerm = true
		return p, nil
	case fn == "contains" && len(rest) == 1:
		// String.contains is Char-based in core, so route through the
		// Cel.Contains typeclass (substring/element/subslice per base type).
		return celApp("contains", kBool, rest[0]), nil
	case fn == "startsWith" && len(rest) == 1:
		return dotApp("startsWith", kBool, rest[0]), nil
	case fn == "endsWith" && len(rest) == 1:
		return dotApp("endsWith", kBool, rest[0]), nil
	case fn == "matches" && len(rest) == 1:
		// RE2 matching has no Lean-core counterpart (and `matches` is a
		// reserved Lean token); Cel.regexMatch is the designated shim.
		// Literal patterns must be inside the subset the Lean engine accepts
		// (RegexAccepted ports its grammar); anything outside would match
		// nothing at runtime — unsound under negation. Accepted patterns are
		// recorded so codegen can add a compile-time #guard backstop.
		if lit, ok := stringLiteral(restArgs[0]); ok {
			if err := RegexAccepted(lit); err != nil {
				return piece{}, fmt.Errorf("regex %q is outside the supported RE2 subset: %v "+
					"(the pure-Lean engine supports literals, classes, escapes, anchors, alternation, "+
					"groups, and quantifiers with bounds ≤ 512; no flags, backreferences, \\b, or named classes)", lit, err)
			}
			t.regexes[lit] = true
		} else {
			// The Lean runtime intentionally treats an unsupported pattern as no
			// match.  That is a safe implementation detail only after codegen has
			// proved that the pattern is in the supported subset.  A dynamic
			// pattern cannot be proved here and, under negation, the fallback would
			// turn a CEL evaluation error into acceptance.  Reject every dynamic
			// operand instead of emitting a proposition with weaker semantics.
			return piece{}, fmt.Errorf("matches() requires a string-literal pattern; dynamic regex patterns cannot be translated soundly")
		}
		return celApp("regexMatch", kBool, rest[0]), nil

	// -- Type conversions ----------------------------------------------------
	case fn == "int" && len(rest) == 0:
		p := celApp("toInt", kTerm)
		p.guards = append(p.guards, t.newGuard("Cel.toIntOk "+recv.at(precApp+1)))
		p.dom = domI64
		return p, nil
	case fn == "uint" && len(rest) == 0:
		p := celApp("toUInt", kTerm)
		p.guards = append(p.guards, t.newGuard("Cel.toUIntOk "+recv.at(precApp+1)))
		p.dom = domU64
		return p, nil
	case fn == "double" && len(rest) == 0:
		// Fold direct literals with CEL-Go. The source certificate checks
		// the resulting bits against the Lean parser, including parse errors.
		if lit, ok := stringLiteral(recvExpr); ok {
			value, valid := parseDouble(lit)
			p := atom(leanFloat(value), kTerm).typed(valueType{dom: domF64})
			if !valid {
				p.guards = []guard{t.newGuard("False")}
			}
			return p, nil
		}
		p := celApp("toDouble", kTerm)
		// A caller without descriptor metadata may supply a String later.
		if recv.dom == nil {
			p.guards = append(p.guards, t.newGuard("Cel.toDoubleOk "+recv.at(precApp+1)))
		}
		p.dom = domF64
		return p, nil
	case fn == "bool" && len(rest) == 0:
		p := celApp("toBool", kBool)
		p.guards = append(p.guards, t.newGuard("Cel.toBoolOk "+recv.at(precApp+1)))
		return p, nil
	case fn == "string" && len(rest) == 0:
		p := celApp("toString", kTerm)
		p.scalar = PathString
		p.guards = append(p.guards, t.newGuard("Cel.toStringOk "+recv.at(precApp+1)))
		p.noArithErr = true
		return p, nil
	case fn == "bytes" && len(rest) == 0:
		if recv.scalar == PathBytes {
			return recv, nil
		}
		return proj("toUTF8", kTerm).typed(valueType{scalar: PathBytes}), nil
	case fn == "timestamp" && len(rest) == 0:
		// Fold literal arguments at translation time so the proposition
		// carries a computable constant rather than a runtime parse.
		if lit, ok := stringLiteral(recvExpr); ok {
			return foldTimestamp(lit)
		}
		p := celApp("timestamp", kTerm)
		p.scalar = PathTimestamp
		p.guards = append(p.guards, t.newGuard("Cel.timestampOk "+recv.at(precApp+1)))
		return p, nil
	case fn == "duration" && len(rest) == 0:
		if lit, ok := stringLiteral(recvExpr); ok {
			return foldDuration(lit)
		}
		p := celApp("duration", kTerm)
		p.scalar = PathDuration
		p.guards = append(p.guards, t.newGuard("Cel.durationOk "+recv.at(precApp+1)))
		return p, nil

	// -- protovalidate extensions ---------------------------------------------
	case fn == "unique" && len(rest) == 0:
		left, right := "a", "b"
		switch elem := recv.iterated(); {
		case elem.enum:
			left, right = "a.toInt32", "b.toInt32"
		case elem.dom == domF32:
			left, right = "a.toFloat", "b.toFloat"
		}
		return piece{text: "Cel.uniqueBy (fun a b => " + left + " == " + right + ") (Cel.toList " + recv.at(precApp+1) + ")",
			prec: precApp, kind: kProp, guards: allGuards()}, nil
	case fn == "isNan" && len(rest) == 0:
		return proj("isNaN", kBool), nil
	case fn == "isInf" && len(rest) == 0:
		return proj("isInf", kBool), nil
	case fn == "isInf" && len(rest) == 1:
		return formatApp("isInfSign"), nil
	case fn == "isEmail" && len(rest) == 0:
		return proj("isEmail", kBool), nil
	case fn == "isHostname" && len(rest) == 0:
		return proj("isHostname", kBool), nil
	case fn == "isUri" && len(rest) == 0:
		return proj("isUri", kBool), nil
	case fn == "isUriRef" && len(rest) == 0:
		return proj("isUriRef", kBool), nil
	case fn == "isIp" && len(rest) <= 1:
		return formatApp("isIp"), nil
	case fn == "isIpPrefix" && len(rest) <= 2:
		if len(rest) == 1 && rest[0].kind == kBool {
			// Single-bool overload isIpPrefix(strict); version stays default.
			named := piece{text: "(strict := " + rest[0].text + ")", prec: precAtom, kind: kBool}
			return dotApp("isIpPrefix", kBool, named), nil
		}
		return formatApp("isIpPrefix"), nil
	case fn == "isHostAndPort" && len(rest) == 1:
		return dotApp("isHostAndPort", kBool, rest[0]), nil

	case strings.HasPrefix(fn, "get"): // getSeconds, getFullYear, ...
		return piece{}, fmt.Errorf("unsupported: timestamp/duration accessor %s() (pending well-known-type support)", fn)
	}

	return piece{}, t.unsupported(fn)
}

// A null test can erase the application that normally lets Lean check
// receiver and argument types. Only admit known overloads in that context.
// The renderer checks arity and the partial conversions themselves.
func (t *translator) validCallOperands(fn string, recv piece, args []piece) bool {
	str := recv.scalar == PathString
	number := numericFamily(recv)
	switch fn {
	case "size":
		return str || recv.scalar == PathBytes || recv.elem != nil
	case "contains", "startsWith", "endsWith":
		if len(args) != 1 {
			return false
		}
		if fn == "contains" && recv.elem != nil && recv.key == nil {
			return checkCarriers(fn, t.normalize(recv).indexed(), t.collectionValue(args[0]).valueType) == nil
		}
		return (str || recv.scalar == PathBytes) && args[0].scalar == recv.scalar
	case "matches":
		return str && len(args) == 1 && args[0].scalar == PathString
	case "int", "uint", "double":
		return str || number != ""
	case "bool":
		return str || recv.scalar == PathBool
	case "string":
		return str || number != "" || recv.scalar == PathBool || recv.scalar == PathBytes
	case "bytes":
		return str || recv.scalar == PathBytes
	case "timestamp", "duration", "isEmail", "isHostname", "isUri", "isUriRef":
		return str
	case "unique":
		return recv.elem != nil && recv.key == nil
	case "isNan":
		return number == "Float"
	case "isInf":
		return number == "Float" && (len(args) == 0 || numericFamily(args[0]) == "Int64")
	case "isIp":
		return str && (len(args) == 0 || numericFamily(args[0]) == "Int64")
	case "isIpPrefix":
		if len(args) == 0 || len(args) == 1 && args[0].scalar == PathBool {
			return str
		}
		return str && numericFamily(args[0]) == "Int64" && (len(args) == 1 || args[1].scalar == PathBool)
	case "isHostAndPort":
		return str && len(args) == 1 && args[0].scalar == PathBool
	}
	return false
}

func stringLiteral(e ast.Expr) (string, bool) {
	if e == nil || e.Kind() != ast.LiteralKind {
		return "", false
	}
	if s, ok := e.AsLiteral().(types.String); ok {
		return string(s), true
	}
	return "", false
}

func parseDouble(text string) (float64, bool) {
	value, valid := types.String(text).ConvertToType(types.DoubleType).(types.Double)
	// Lean's logical Float model identifies all NaNs with this quiet NaN.
	if math.IsNaN(float64(value)) {
		return math.Float64frombits(0x7ff8000000000000), valid
	}
	return float64(value), valid
}

// leanIntArg renders a signed integer as an application argument (negative
// values need parentheses in argument position).
func leanIntArg(v int64) string {
	if v < 0 {
		return "(" + strconv.FormatInt(v, 10) + ")"
	}
	return strconv.FormatInt(v, 10)
}

func foldTimestamp(lit string) (piece, error) {
	ts, err := time.Parse(time.RFC3339Nano, lit)
	if err != nil {
		return piece{}, fmt.Errorf("invalid timestamp literal %q: %w", lit, err)
	}
	if ts.Unix() < -62135596800 || ts.Unix() > 253402300799 {
		return piece{}, fmt.Errorf("timestamp literal %q is outside the CEL range", lit)
	}
	text := "Cel.Timestamp.mk " + leanIntArg(ts.Unix()) + " " + leanIntArg(int64(ts.Nanosecond()))
	return piece{text: text, prec: precApp, kind: kTerm, valueType: valueType{scalar: PathTimestamp}}, nil
}

func foldDuration(lit string) (piece, error) {
	d, err := time.ParseDuration(lit)
	if err != nil {
		return piece{}, fmt.Errorf("invalid duration literal %q: %w", lit, err)
	}
	// CEL durations decompose into whole seconds plus same-sign nanos.
	secs := int64(d / time.Second)
	nanos := int64(d % time.Second)
	text := "Cel.Duration.mk " + leanIntArg(secs) + " " + leanIntArg(nanos)
	return piece{text: text, prec: precApp, kind: kTerm, valueType: valueType{scalar: PathDuration}}, nil
}

func (t *translator) unsupported(fn string) error {
	return fmt.Errorf("unsupported CEL function %q (supported: size, contains, startsWith, endsWith, matches, "+
		"has, all, exists, exists_one, map, filter, in, int, uint, double, string, bytes, bool, dyn, "+
		"timestamp, duration, unique, isNan, isInf, isEmail, isHostname, isUri, isUriRef, isIp, isIpPrefix, isHostAndPort)", fn)
}

// macro renders the CEL comprehension macros against Lean's binder notation:
//
//	r.all(v, p)        ∀ v ∈ r, p
//	r.exists(v, p)     ∃ v ∈ r, p
//	r.exists_one(v, p) r.countP (fun v => p) = 1
//	r.map(v, e)        r.map (fun v => e)
//	r.map(v, p, e)     (r.filter (fun v => p)).map (fun v => e)
//	r.filter(v, p)     r.filter (fun v => p)
//
// exists_one deliberately avoids ∃! — CEL counts satisfying elements, so
// duplicates in the collection must count separately.
func (t *translator) macro(fn string, c ast.CallExpr) (piece, error) {
	args := c.Args()
	wantArgs := 2
	if fn == "map" && len(args) == 3 {
		wantArgs = 3
	}
	if len(args) != wantArgs {
		return piece{}, fmt.Errorf("%s() expects %d arguments, got %d", fn, wantArgs, len(args))
	}
	if args[0].Kind() != ast.IdentKind {
		return piece{}, fmt.Errorf("%s() iteration variable must be a simple identifier", fn)
	}
	v := args[0].AsIdent()

	recv, err := t.expr(c.Target())
	if err != nil {
		return piece{}, err
	}
	if t.comparingNull && recv.elem == nil {
		return piece{}, fmt.Errorf("CEL %s() requires a list or map", fn)
	}

	// Keep free names in substitutions (including presence tests) and outer
	// binders distinct from the element, even after alpha-renaming.
	emitted := v
	if t.ambient[v] || len(t.bound[v]) > 0 {
		emitted = freshName(v, t.used)
		t.used[emitted] = true
	}
	// The binder ranges over the receiver's elements (a map's keys), so it
	// inherits their descriptor typing: literals it meets are range-checked
	// against the element domain and enum elements get their integer view.
	_, direct := t.pathOf(c.Target())
	recv = recv.asArray()
	if recv.key != nil && (recv.key.dom != nil || (fn != "all" && fn != "exists")) {
		// Map comprehensions iterate over keys. Array operations on the
		// resulting sequence must not dispatch to HashMap.map or filter.
		recv.text, recv.prec = "(Cel.toList "+recv.at(precApp+1)+").toArray", precAtom
	}
	t.bound[v] = append(t.bound[v], binding{lean: emitted, direct: direct, typ: recv.iterated()})
	defer func() { t.bound[v] = t.bound[v][:len(t.bound[v])-1] }()

	body := func(e ast.Expr, adapt func(piece) piece) (piece, error) {
		p, err := t.expr(e)
		if err != nil {
			return piece{}, err
		}
		if t.comparingNull && (fn != "map" || e.ID() != args[len(args)-1].ID()) && p.scalar != PathBool {
			return piece{}, fmt.Errorf("CEL %s() requires a Bool predicate", fn)
		}
		return adapt(p), nil
	}
	// Let Lean infer computed sequence types before it synthesizes
	// Decidable for a quantified predicate. A lambda may occur anywhere
	// inside the sequence, including in an element of a list literal.
	quantify := func(q, predicate string) string {
		source, prefix := recv.at(precCmp+1), ""
		if !direct && recv.elem != nil && recv.key == nil {
			source = freshName("elements", t.used)
			prefix = "let " + source + " := " + recv.text + "; "
		}
		return prefix + q + " " + leanIdent(emitted) + " ∈ " + source + ", " + predicate
	}
	// hoistBodyGuards relocates a lambda body's pending guards. Dependent
	// guards (getElem proofs) cannot leave the body — error. Arithmetic
	// side-conditions hoist to one quantified definedness guard over the
	// receiver: CEL's non-absorbing comprehensions (map/filter/exists_one)
	// error when any element's body errors, so demanding every element's
	// side-conditions matches error ⇒ fail. A filtered map checks transform
	// definedness only for selected elements.
	hoistBodyGuardsWhen := func(p piece, selected *piece) (piece, []guard, error) {
		if len(p.guards) == 0 {
			return p, nil, nil
		}
		conds := make([]string, 0, len(p.guards))
		for _, g := range p.guards {
			if g.dependent {
				return piece{}, nil, fmt.Errorf("indexing with CEL error semantics inside a %s() body is not supported; "+
					"restructure the rule (e.g. hoist the indexed access out of the %s body)", fn, fn)
			}
			conds = append(conds, g.cond)
		}
		p.guards = nil
		condition := strings.Join(conds, " ∧ ")
		if selected != nil {
			condition = t.liftProp(*selected).at(precArrow+1) + " → " + condition
		}
		hoisted := t.newGuard("(" + quantify("∀", condition) + ")")
		return p, []guard{hoisted}, nil
	}
	hoistBodyGuards := func(p piece) (piece, []guard, error) {
		return hoistBodyGuardsWhen(p, nil)
	}
	lambda := func(p piece) string { return "(fun " + leanIdent(emitted) + " => " + p.text + ")" }

	switch fn {
	case "all", "exists":
		p, err := body(args[1], t.liftProp)
		if err != nil {
			return piece{}, err
		}
		p = t.closeGuards(p)
		q := "∀"
		dual := "∃"
		if fn == "exists" {
			q = "∃"
			dual = "∀"
		}
		out := piece{
			text:   quantify(q, p.text),
			prec:   precLow,
			kind:   kProp,
			guards: recv.guards,
		}
		if p.falsehood != nil {
			out.falsehood = &piece{
				text: quantify(dual, t.falseBranch(p).text),
				prec: precLow, kind: kProp,
			}
		}
		return out, nil
	case "exists_one", "existsOne":
		p, err := body(args[1], t.boolify)
		if err != nil {
			return piece{}, err
		}
		p, hoisted, err := hoistBodyGuards(p)
		if err != nil {
			return piece{}, err
		}
		countP := piece{
			text:   recv.at(precApp+1) + ".countP " + lambda(p),
			prec:   precApp,
			kind:   kTerm,
			guards: append(append([]guard{}, recv.guards...), hoisted...),
		}
		return t.binary(cmpOp("="), countP, atom("1", kTerm)), nil
	case "filter":
		p, err := body(args[1], t.boolify)
		if err != nil {
			return piece{}, err
		}
		p, hoisted, err := hoistBodyGuards(p)
		if err != nil {
			return piece{}, err
		}
		return piece{
			text:      recv.at(precApp+1) + ".filter " + lambda(p),
			prec:      precApp,
			kind:      kTerm,
			guards:    append(append([]guard{}, recv.guards...), hoisted...),
			valueType: arrayOf(recv.iterated()),
		}, nil
	case "map":
		if len(args) == 3 {
			pred, err := body(args[1], t.boolify)
			if err != nil {
				return piece{}, err
			}
			mapped, err := body(args[2], t.collectionValue)
			if err != nil {
				return piece{}, err
			}
			pred, hoistedP, err := hoistBodyGuards(pred)
			if err != nil {
				return piece{}, err
			}
			mapped, hoistedM, err := hoistBodyGuardsWhen(mapped, &pred)
			if err != nil {
				return piece{}, err
			}
			filtered := piece{text: recv.at(precApp+1) + ".filter " + lambda(pred), prec: precApp, kind: kTerm}
			guards := append(append([]guard{}, recv.guards...), hoistedP...)
			guards = append(guards, hoistedM...)
			return piece{text: filtered.at(precApp+1) + ".map " + lambda(mapped), prec: precApp, kind: kTerm, guards: guards,
				valueType: arrayOf(mapped.valueType)}, nil
		}
		mapped, err := body(args[1], t.collectionValue)
		if err != nil {
			return piece{}, err
		}
		mapped, hoisted, err := hoistBodyGuards(mapped)
		if err != nil {
			return piece{}, err
		}
		return piece{
			text:      recv.at(precApp+1) + ".map " + lambda(mapped),
			prec:      precApp,
			kind:      kTerm,
			guards:    append(append([]guard{}, recv.guards...), hoisted...),
			valueType: arrayOf(mapped.valueType),
		}, nil
	}
	return piece{}, t.unsupported(fn)
}
