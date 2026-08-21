package leanvalidate

import (
	"fmt"
	"strings"

	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	authzpb "github.com/petersonbill64/protovalidate-lean/gen/pb64/authz/v1"
)

const (
	principalFullName = "pb64.authz.v1.Principal"
)

// authorizationRule is the small generator-facing view of the public
// CelConstraint binding.
type authorizationRule struct {
	id         string
	message    string
	expression string
}

type methodAuthorization struct {
	requireAuthenticated bool
	rules                []authorizationRule
}

// parseMethodAuthorization reads the registered pb64.authz.v1.method
// extension. Importing authzpb registers the extension before main unmarshals
// CodeGeneratorRequest, exactly as the existing buf.validate option path does.
func parseMethodAuthorization(method *protogen.Method) (*methodAuthorization, error) {
	opts, ok := method.Desc.Options().(*descriptorpb.MethodOptions)
	if !ok || opts == nil {
		return nil, nil
	}
	if !proto.HasExtension(opts, authzpb.E_Method) {
		return nil, nil
	}
	ext, ok := proto.GetExtension(opts, authzpb.E_Method).(*authzpb.MethodAuthorization)
	if !ok || ext == nil {
		return nil, fmt.Errorf("pb64.authz.v1.method has unexpected Go type %T", ext)
	}
	found := &methodAuthorization{requireAuthenticated: ext.GetRequireAuthenticated()}
	for _, rule := range ext.GetCel() {
		found.rules = append(found.rules, authorizationRule{
			id: rule.GetId(), message: rule.GetMessage(), expression: rule.GetExpression(),
		})
	}
	if !found.requireAuthenticated {
		return nil, fmt.Errorf("pb64.authz.v1.method requires require_authenticated: true")
	}
	if len(found.rules) > maxChainRules {
		return nil, fmt.Errorf("method has %d CEL constraints; maximum supported is %d", len(found.rules), maxChainRules)
	}
	ids := map[string]bool{}
	names := map[string]string{}
	for i, rule := range found.rules {
		if strings.TrimSpace(rule.id) == "" {
			return nil, fmt.Errorf("cel[%d].id must be non-empty", i)
		}
		if ids[rule.id] {
			return nil, fmt.Errorf("duplicate CEL constraint id %q", rule.id)
		}
		ids[rule.id] = true
		if strings.TrimSpace(rule.expression) == "" {
			return nil, fmt.Errorf("CEL constraint %q has an empty expression", rule.id)
		}
		name := sanitizeRuleID(rule.id, i)
		if previous, exists := names[name]; exists {
			return nil, fmt.Errorf("CEL constraint ids %q and %q both normalize to Lean name %q", previous, rule.id, name)
		}
		names[name] = rule.id
	}
	return found, nil
}
