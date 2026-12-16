package celtolean

// Helpers exported for the protoc plugin (protoc-gen-lean-protovalidate),
// which composes emitted expressions into full declarations and needs the
// same lexical conventions the translator uses.

import (
	"strings"

	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/operators"
)

// LeanIdent renders a proto-derived name component as a Lean identifier,
// guillemet-quoting reserved words.
func LeanIdent(name string) string { return leanIdent(name) }

// Match Protobuf/Codegen/Model.lean's sanitizeFieldName for ordinary fields
// and oneof members. The generator retains the original oneof group name.
func protoFieldName(name string) string {
	switch name {
	case "toMessage", "fromMessage", "fromMessage?", "builder", "merge", "decoder?", "decoder_rep",
		"decoder_rep_packed", "Default.Value", "Unknown.Fields", "encode", "decode":
		return name + "_"
	}
	return name
}

// ProtoFieldIdent renders a base protobuf projection or oneof constructor.
func ProtoFieldIdent(name string) string {
	return protoIdent(protoFieldName(name))
}

// ProtoEnumIdent mirrors sanitizeEnumValueName in Protobuf/Codegen/Model.lean.
// Enum helpers reserve a different set of names from message helpers.
func ProtoEnumIdent(name string) string {
	switch name {
	case "toInt32", "fromInt32", "builder", "decoder?", "decoder_rep", "decoder_rep_packed",
		"Default.Value", "Unknown.Value":
		name += "_"
	}
	return protoIdent(name)
}

func protoIdent(name string) string {
	if strings.ContainsAny(name, ".?") || strings.Trim(name, "_") == "" {
		return "«" + name + "»"
	}
	return leanIdent(name)
}

// LeanString renders s as a Lean string literal.
func LeanString(s string) string { return leanString(s) }

// PathAttrForKind resolves a proto scalar-kind name ("int32", "uint64",
// "float", "enum", ...) to its descriptor-derived path attribute. The
// corpus driver uses it to state a row's field type the way the plugin's
// descriptor walk would.
func PathAttrForKind(name string) (PathAttr, bool) {
	a, ok := map[string]PathAttr{
		"bool":     PathBool,
		"string":   PathString,
		"bytes":    PathBytes,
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

// PathAttrsForLeanType mirrors descriptor paths in the corpus drivers.
// Array, List and Std.HashMap may nest, with scalar protobuf keys for maps.
// An explicit domain also covers user-defined types such as protobuf enums.
func PathAttrsForLeanType(leanType string, attr PathAttr) map[string]PathAttr {
	scalars := map[string]PathAttr{
		"Int32": PathInt32, "Int64": PathInt64, "UInt32": PathUInt32,
		"UInt64": PathUInt64, "Float32": PathFloat, "Float": PathDouble, "Bool": PathBool,
		"String": PathString, "ByteArray": PathBytes,
		"Cel.Duration": PathDuration, "google.protobuf.Duration": PathDuration,
		"Cel.Timestamp": PathTimestamp, "google.protobuf.Timestamp": PathTimestamp,
	}
	attrs := map[string]PathAttr{}
	path, index := "", ""
	for {
		leanType = strings.TrimSpace(leanType)
		if strings.HasPrefix(leanType, "(") && strings.HasSuffix(leanType, ")") {
			leanType = strings.TrimSpace(leanType[1 : len(leanType)-1])
		}
		if elem, ok := strings.CutPrefix(leanType, "List "); ok {
			attrs[path] = PathList
			path, index, leanType = IterElem(path), IndexElem(path), elem
			continue
		}
		if elem, ok := strings.CutPrefix(leanType, "Array "); ok {
			attrs[path] = PathArray
			path, index, leanType = IterElem(path), IndexElem(path), elem
			continue
		}
		if strings.HasPrefix(leanType, "Option ") {
			attrs[path] = PathOption
			return attrs
		}
		if rest, ok := strings.CutPrefix(leanType, "Std.HashMap "); ok {
			key, value, _ := strings.Cut(strings.TrimSpace(rest), " ")
			attrs[path] = PathMapSelect
			if a := scalars[key]; a != 0 {
				attrs[IterElem(path)] = a
			}
			if attr == PathMapSelect {
				attr = 0
			}
			path, index, leanType = IndexElem(path), "", value
			continue
		}
		if attr == 0 {
			attr = scalars[leanType]
		}
		// The corpus also uses generated message types. Without a scalar
		// domain they must not act like the open element type of [].
		if attr == 0 && leanType != "" {
			attr = PathMessage
		}
		if attr != 0 {
			attrs[path] = attr
			if index != "" {
				attrs[index] = attr
			}
		}
		return attrs
	}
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
	return analyzePaths(root).paths, nil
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
	return analyzePaths(root).uses, nil
}

func (o valueType) directPath() (string, bool) {
	if o.direct {
		return o.paths[0], true
	}
	return "", false
}

// A descent extends every protobuf path and unwraps one level of each
// computed collection. Map field syntax consumes the same child as indexing.
func (o valueType) descend(child *valueType, extend func(string) string) valueType {
	result := valueType{direct: o.direct}
	for _, path := range o.paths {
		result.paths = append(result.paths, extend(path))
	}
	if child != nil {
		return mergeTypes(result, *child)
	}
	return result
}

func (o valueType) field(name string) valueType {
	// Only a map can supply a value by field name. A list's elements
	// are reachable through indexing and iteration alone.
	var child *valueType
	if o.key != nil {
		child = o.elem
	}
	return o.descend(child, func(path string) string {
		if path == "" {
			return name
		}
		return path + "." + name
	})
}

func (o valueType) element(iter bool) valueType {
	if iter {
		child := o.elem
		if o.key != nil {
			child = o.key
		}
		return o.descend(child, IterElem)
	}
	return o.descend(o.elem, IndexElem)
}

type pathAnalysis struct {
	paths map[string]bool
	uses  map[string]SelectUse
	byID  map[int64]valueType
}

// Follow each expression once, using the same lexical scope for descriptor
// discovery, presence/value classification and the translator.
func analyzePaths(root ast.Expr) pathAnalysis {
	a := pathAnalysis{map[string]bool{}, map[string]SelectUse{}, map[int64]valueType{}}
	env := map[string]valueType{"this": {paths: []string{""}, direct: true}}
	record := func(o valueType) {
		for _, path := range o.paths {
			if path != "" {
				a.paths[path] = true
			}
		}
	}
	value := SelectUse{Value: true}
	var visit func(ast.Expr, SelectUse) valueType
	visit = func(e ast.Expr, use SelectUse) valueType {
		var result valueType
		switch e.Kind() {
		case ast.IdentKind:
			result = env[e.AsIdent()]
		case ast.SelectKind:
			sel := e.AsSelect()
			result = visit(sel.Operand(), SelectUse{}).field(sel.FieldName())
			record(result)
			if use.Value || use.Presence {
				for _, path := range result.paths {
					if path != "" {
						prev := a.uses[path]
						a.uses[path] = SelectUse{Value: prev.Value || use.Value, Presence: prev.Presence || use.Presence}
					}
				}
			}
		case ast.CallKind:
			c := e.AsCall()
			if v, recv, body, ok := comprehension(c); ok {
				elem := visit(recv, value).element(true)
				record(elem)
				outer := env[v]
				env[v] = elem
				var mapped valueType
				for _, expr := range body {
					mapped = visit(expr, value)
				}
				env[v] = outer
				switch c.FunctionName() {
				case "filter":
					result = arrayOf(elem)
				case "map":
					result = arrayOf(mapped)
				}
				break
			}
			args := c.Args()
			switch {
			case !c.IsMemberFunction() && c.FunctionName() == "has" && len(args) == 1:
				visit(args[0], SelectUse{Presence: true})
			case c.FunctionName() == operators.Index && len(args) == 2:
				result = visit(args[0], value).element(false)
				record(result)
				visit(args[1], value)
			case !c.IsMemberFunction() && c.FunctionName() == "dyn" && len(args) == 1:
				result = visit(args[0], value)
				result.direct = false
			case c.FunctionName() == operators.Conditional && len(args) == 3:
				visit(args[0], value)
				result = mergeTypes(visit(args[1], value), visit(args[2], value))
			case c.FunctionName() == operators.Add && len(args) == 2:
				result = mergeTypes(visit(args[0], value), visit(args[1], value))
			default:
				if c.IsMemberFunction() {
					visit(c.Target(), value)
				}
				for _, arg := range args {
					visit(arg, value)
				}
			}
		case ast.ListKind:
			var elem valueType
			for _, item := range e.AsList().Elements() {
				elem = mergeTypes(elem, visit(item, value))
			}
			result = arrayOf(elem)
		case ast.MapKind:
			var key, val valueType
			for _, entry := range e.AsMap().Entries() {
				me := entry.AsMapEntry()
				key = mergeTypes(key, visit(me.Key(), value))
				val = mergeTypes(val, visit(me.Value(), value))
			}
			result = mapOf(key, val)
		case ast.StructKind:
			for _, f := range e.AsStruct().Fields() {
				visit(f.AsStructField().Value(), value)
			}
		}
		a.byID[e.ID()] = result
		return result
	}
	visit(root, value)
	return a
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
