package celtolean

// Helpers exported for the protoc plugin (protoc-gen-lean-protovalidate),
// which composes emitted expressions into full declarations and needs the
// same lexical conventions the translator uses.

import (
	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/operators"
)

// LeanIdent renders a proto-derived name component as a Lean identifier,
// guillemet-quoting reserved words.
func LeanIdent(name string) string { return leanIdent(name) }

// LeanString renders s as a Lean string literal.
func LeanString(s string) string { return leanString(s) }

// PathAttrForKind resolves a proto scalar-kind name ("int32", "uint64",
// "float", "enum", ...) to the PathAttr carrying its numeric domain. The
// corpus driver uses it to state a row's field type the way the plugin's
// descriptor walk would.
func PathAttrForKind(name string) (PathAttr, bool) {
	a, ok := map[string]PathAttr{
		"enum":     PathEnumInt,
		"int32":    PathInt32,
		"sint32":   PathInt32,
		"sfixed32": PathInt32,
		"int64":    PathInt64,
		"sint64":   PathInt64,
		"sfixed64": PathInt64,
		"uint32":   PathUInt32,
		"fixed32":  PathUInt32,
		"uint64":   PathUInt64,
		"fixed64":  PathUInt64,
		"float":    PathFloat,
		"double":   PathDouble,
	}[name]
	return a, ok
}

// Idents parses a CEL expression and returns every identifier occurring in
// it (free identifiers and comprehension variables alike). Codegen uses this
// to choose binder names that can neither collide nor capture.
func Idents(cel string) (map[string]bool, error) {
	root, err := parseCEL(cel)
	if err != nil {
		return nil, err
	}
	out := map[string]bool{}
	collectIdents(root, out)
	return out, nil
}

// FreeIdents parses a CEL expression and returns identifiers that are neither
// the standard `this` value nor variables bound by a CEL comprehension macro.
// Function names are calls, not identifiers, and therefore do not appear.
//
// Message validation intentionally permits free names so generated Lean can
// resolve constants supplied by its surrounding context. Security-sensitive
// method authorization uses this stricter view to require every data access to
// start at the descriptor-checked `this.principal` or `this.request` roots.
func FreeIdents(cel string) (map[string]bool, error) {
	root, err := parseCEL(cel)
	if err != nil {
		return nil, err
	}
	out := map[string]bool{}
	collectFreeIdents(root, map[string]int{}, out)
	delete(out, "this")
	return out, nil
}

func collectFreeIdents(e ast.Expr, bound map[string]int, out map[string]bool) {
	push := func(name string) {
		if name != "" {
			bound[name]++
		}
	}
	pop := func(name string) {
		if name == "" {
			return
		}
		if bound[name] == 1 {
			delete(bound, name)
		} else {
			bound[name]--
		}
	}

	switch e.Kind() {
	case ast.IdentKind:
		name := e.AsIdent()
		if bound[name] == 0 {
			out[name] = true
		}
	case ast.SelectKind:
		collectFreeIdents(e.AsSelect().Operand(), bound, out)
	case ast.CallKind:
		c := e.AsCall()
		if v, recv, body, ok := comprehension(c); ok {
			collectFreeIdents(recv, bound, out)
			push(v)
			for _, a := range body {
				collectFreeIdents(a, bound, out)
			}
			pop(v)
			return
		}
		if c.IsMemberFunction() {
			collectFreeIdents(c.Target(), bound, out)
		}
		for _, a := range c.Args() {
			collectFreeIdents(a, bound, out)
		}
	case ast.ListKind:
		for _, el := range e.AsList().Elements() {
			collectFreeIdents(el, bound, out)
		}
	case ast.MapKind:
		for _, entry := range e.AsMap().Entries() {
			me := entry.AsMapEntry()
			collectFreeIdents(me.Key(), bound, out)
			collectFreeIdents(me.Value(), bound, out)
		}
	case ast.StructKind:
		for _, f := range e.AsStruct().Fields() {
			collectFreeIdents(f.AsStructField().Value(), bound, out)
		}
	case ast.ComprehensionKind:
		// Macro expansion is disabled by parseCEL, but handle native
		// comprehensions defensively for callers that may supply one later.
		co := e.AsComprehension()
		collectFreeIdents(co.IterRange(), bound, out)
		collectFreeIdents(co.AccuInit(), bound, out)
		push(co.IterVar())
		push(co.IterVar2())
		push(co.AccuVar())
		collectFreeIdents(co.LoopCondition(), bound, out)
		collectFreeIdents(co.LoopStep(), bound, out)
		pop(co.IterVar())
		pop(co.IterVar2())
		collectFreeIdents(co.Result(), bound, out)
		pop(co.AccuVar())
	}
}

// SelectPaths parses a CEL expression and returns every dotted field path
// rooted at `this` occurring in it (full chains; walking a chain visits its
// prefixes), including the container descents `IterElem`/`IndexElem` name:
// a comprehension binder and an indexed element are values the plugin must
// type too. The plugin resolves these against the proto descriptors to build
// Options.PathAttrs (enum integer views, map selection sugar, numeric
// domains).
func SelectPaths(cel string) (map[string]bool, error) {
	root, err := parseCEL(cel)
	if err != nil {
		return nil, err
	}
	out := map[string]bool{}
	collectSelectPaths(root, map[string]string{}, out)
	return out, nil
}

// SelectUse records whether a descriptor path is consumed as a CEL value or
// only queried by has(). This distinction lets descriptor-aware callers fail
// closed when their target language cannot render a value-or-default view,
// without rejecting presence tests that do have an exact translation.
type SelectUse struct {
	Value    bool
	Presence bool
}

// SelectUses returns the terminal, this-rooted select expressions in cel.
// Comprehension binders and index results use the same []/[*] path spelling as
// SelectPaths. Prefix selects that only form a longer field chain are not
// reported as terminal values: the translator renders those with generated
// protobuf default getters.
func SelectUses(cel string) (map[string]SelectUse, error) {
	root, err := parseCEL(cel)
	if err != nil {
		return nil, err
	}
	out := map[string]SelectUse{}
	collectSelectUses(root, map[string]string{}, out, false)
	return out, nil
}

func collectSelectUses(e ast.Expr, env map[string]string, out map[string]SelectUse, chainOperand bool) {
	lookup := func(name string) (string, bool) { p, ok := env[name]; return p, ok }
	record := func(x ast.Expr, presence bool) {
		if p, ok := celPath(x, lookup); ok && p != "" {
			use := out[p]
			if presence {
				use.Presence = true
			} else {
				use.Value = true
			}
			out[p] = use
		}
	}

	switch e.Kind() {
	case ast.SelectKind:
		if !chainOperand {
			record(e, false)
		}
		// A select used solely as the operand of another select is an
		// intermediate protobuf-message hop, not a raw leaf value.
		collectSelectUses(e.AsSelect().Operand(), env, out, true)
		return
	case ast.CallKind:
		c := e.AsCall()
		if !c.IsMemberFunction() && c.FunctionName() == "has" && len(c.Args()) == 1 {
			record(c.Args()[0], true)
			if c.Args()[0].Kind() == ast.SelectKind {
				collectSelectUses(c.Args()[0].AsSelect().Operand(), env, out, true)
			} else {
				collectSelectUses(c.Args()[0], env, out, false)
			}
			return
		}
		if v, recv, body, ok := comprehension(c); ok {
			collectSelectUses(recv, env, out, false)
			inner := env
			if p, known := celPath(recv, lookup); known {
				inner = make(map[string]string, len(env)+1)
				for k, val := range env {
					inner[k] = val
				}
				inner[v] = IterElem(p)
			} else if _, shadowed := env[v]; shadowed {
				inner = make(map[string]string, len(env))
				for k, val := range env {
					inner[k] = val
				}
				delete(inner, v)
			}
			for _, a := range body {
				collectSelectUses(a, inner, out, false)
			}
			return
		}
		if c.IsMemberFunction() {
			collectSelectUses(c.Target(), env, out, false)
		}
		for _, a := range c.Args() {
			collectSelectUses(a, env, out, false)
		}
		return
	case ast.ListKind:
		for _, el := range e.AsList().Elements() {
			collectSelectUses(el, env, out, false)
		}
	case ast.MapKind:
		for _, entry := range e.AsMap().Entries() {
			me := entry.AsMapEntry()
			collectSelectUses(me.Key(), env, out, false)
			collectSelectUses(me.Value(), env, out, false)
		}
	case ast.StructKind:
		for _, f := range e.AsStruct().Fields() {
			collectSelectUses(f.AsStructField().Value(), env, out, false)
		}
	case ast.ComprehensionKind:
		co := e.AsComprehension()
		collectSelectUses(co.IterRange(), env, out, false)
		collectSelectUses(co.AccuInit(), env, out, false)
		collectSelectUses(co.LoopCondition(), env, out, false)
		collectSelectUses(co.LoopStep(), env, out, false)
		collectSelectUses(co.Result(), env, out, false)
	}
}

// collectSelectPaths walks e under `env`, which maps comprehension variables
// in scope to the path of the value they range over.
func collectSelectPaths(e ast.Expr, env map[string]string, out map[string]bool) {
	lookup := func(name string) (string, bool) { p, ok := env[name]; return p, ok }
	record := func(x ast.Expr) {
		if p, ok := celPath(x, lookup); ok && p != "" {
			out[p] = true
		}
	}
	switch e.Kind() {
	case ast.SelectKind:
		record(e)
	case ast.CallKind:
		c := e.AsCall()
		// Indexing yields a value whose type the plugin must supply.
		if !c.IsMemberFunction() && c.FunctionName() == operators.Index && len(c.Args()) == 2 {
			record(e)
		}
		// A comprehension binds its variable to the receiver's elements; walk
		// the body with that binding so paths through it resolve.
		if v, recv, body, ok := comprehension(c); ok {
			collectSelectPaths(recv, env, out)
			inner := env
			if p, known := celPath(recv, lookup); known {
				elem := IterElem(p)
				out[elem] = true
				inner = make(map[string]string, len(env)+1)
				for k, val := range env {
					inner[k] = val
				}
				inner[v] = elem
			} else if _, shadowed := env[v]; shadowed {
				inner = make(map[string]string, len(env))
				for k, val := range env {
					inner[k] = val
				}
				delete(inner, v)
			}
			for _, a := range body {
				collectSelectPaths(a, inner, out)
			}
			return
		}
	}
	switch e.Kind() {
	case ast.SelectKind:
		collectSelectPaths(e.AsSelect().Operand(), env, out)
	case ast.CallKind:
		c := e.AsCall()
		if c.IsMemberFunction() {
			collectSelectPaths(c.Target(), env, out)
		}
		for _, a := range c.Args() {
			collectSelectPaths(a, env, out)
		}
	case ast.ListKind:
		for _, el := range e.AsList().Elements() {
			collectSelectPaths(el, env, out)
		}
	case ast.MapKind:
		for _, entry := range e.AsMap().Entries() {
			me := entry.AsMapEntry()
			collectSelectPaths(me.Key(), env, out)
			collectSelectPaths(me.Value(), env, out)
		}
	case ast.StructKind:
		for _, f := range e.AsStruct().Fields() {
			collectSelectPaths(f.AsStructField().Value(), env, out)
		}
	case ast.ComprehensionKind:
		co := e.AsComprehension()
		collectSelectPaths(co.IterRange(), env, out)
		collectSelectPaths(co.AccuInit(), env, out)
		collectSelectPaths(co.LoopCondition(), env, out)
		collectSelectPaths(co.LoopStep(), env, out)
		collectSelectPaths(co.Result(), env, out)
	}
}

// comprehension recognizes the CEL macros that bind an iteration variable
// (parsed as ordinary calls, since macro expansion is disabled), returning the
// variable, the receiver it ranges over, and the sub-expressions in its scope.
func comprehension(c ast.CallExpr) (v string, recv ast.Expr, body []ast.Expr, ok bool) {
	if !c.IsMemberFunction() {
		return "", nil, nil, false
	}
	switch c.FunctionName() {
	case "all", "exists", "exists_one", "existsOne", "filter":
		if len(c.Args()) != 2 {
			return "", nil, nil, false
		}
	case "map":
		if len(c.Args()) != 2 && len(c.Args()) != 3 {
			return "", nil, nil, false
		}
	default:
		return "", nil, nil, false
	}
	args := c.Args()
	if args[0].Kind() != ast.IdentKind {
		return "", nil, nil, false
	}
	return args[0].AsIdent(), c.Target(), args[1:], true
}
