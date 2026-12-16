package leanvalidate

// The translator needs descriptor types for Boolean predicates, enum number
// projections, guarded map selection, literal ranges and arithmetic width.
// Resolve every `this`-rooted path and pass the resulting classification to
// celtolean.Options.PathAttrs and MessageTypes.
//
// Unknown field names along a path are left unclassified: heads are already
// rejected (ThisFields) or surface as Lean elaboration errors on the base
// types, exactly as before. Selecting *through* an enum-typed field is
// impossible in CEL and rejected here with a source-located error.

import (
	"fmt"
	"sort"
	"strings"

	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/petersonbill64/protovalidate-lean/celtolean"
)

// Preserve nominal message identities alongside the scalar and container
// attributes. Two paths may have the same field layout yet refer to
// different Lean structures.
type pathTypes struct {
	attrs    map[string]celtolean.PathAttr
	messages map[string]string
	views    map[string]celtolean.FieldView
}

func (p *pathTypes) record(path string, attr celtolean.PathAttr, msg protoreflect.MessageDescriptor) {
	if attr == 0 {
		return
	}
	if p.attrs == nil {
		p.attrs = map[string]celtolean.PathAttr{}
	}
	p.attrs[path] = attr
	if msg != nil {
		if p.messages == nil {
			p.messages = map[string]string{}
		}
		p.messages[path] = string(msg.FullName())
	}
}

func (p pathTypes) options(opts celtolean.Options) celtolean.Options {
	opts.PathAttrs, opts.MessageTypes, opts.FieldViews = p.attrs, p.messages, p.views
	return opts
}

// pathAttrsForMessage classifies the select paths of a message-level rule.
func pathAttrsForMessage(msg protoreflect.MessageDescriptor, cel string) (pathTypes, error) {
	paths, err := celtolean.SelectPaths(cel)
	if err != nil {
		return pathTypes{}, err
	}
	var attrs pathTypes
	err = attrs.resolve(paths, resolveNode{msg: msg}, "")
	return attrs, err
}

// pathAttrsForAuthorization classifies paths in the synthetic method-policy
// value `{ principal, request }`. The two roots intentionally remain visible
// in the returned keys because celtolean tracks paths using the original CEL
// spelling even after ThisFields substitutes the corresponding Lean views.
func pathAttrsForAuthorization(principal, request protoreflect.MessageDescriptor, cel string) (pathTypes, error) {
	paths, err := celtolean.SelectPaths(cel)
	if err != nil {
		return pathTypes{}, err
	}
	var out pathTypes
	for _, root := range []struct {
		name string
		msg  protoreflect.MessageDescriptor
	}{{"principal", principal}, {"request", request}} {
		sub := map[string]bool{}
		prefix := root.name + "."
		for path := range paths {
			if strings.HasPrefix(path, prefix) {
				relative := strings.TrimPrefix(path, prefix)
				if err := validateDescriptorPath(relative, resolveNode{msg: root.msg}); err != nil {
					return pathTypes{}, fmt.Errorf("path this.%s: %w", path, err)
				}
				sub[relative] = true
			}
		}
		if err := out.resolve(sub, resolveNode{msg: root.msg}, root.name); err != nil {
			return pathTypes{}, err
		}
	}
	return out, nil
}

// pathFieldsForAuthorization renders descriptor-accurate protobuf CEL views
// below the synthetic principal/request roots. Base Lean messages store
// explicit-presence fields as Option and oneofs under their group field, while
// CEL direct access observes a zero/default value. Exact path overrides keep
// those semantics for method rules just as message-rule ThisFields does.
func pathFieldsForAuthorization(principal, request protoreflect.MessageDescriptor,
	principalText, requestText, cel string) (map[string]celtolean.ThisField, error) {
	paths, err := celtolean.SelectPaths(cel)
	if err != nil {
		return nil, err
	}
	out := map[string]celtolean.ThisField{}
	for _, root := range []struct {
		name string
		msg  protoreflect.MessageDescriptor
		text string
	}{{"principal", principal, principalText}, {"request", request, requestText}} {
		prefix := root.name + "."
		for path := range paths {
			if !strings.HasPrefix(path, prefix) {
				continue
			}
			relative := strings.TrimPrefix(path, prefix)
			view, fixed, err := descriptorCELPathView(root.msg, root.text, relative)
			if err != nil {
				return nil, fmt.Errorf("path this.%s: %w", path, err)
			}
			if fixed {
				out[path] = view
			}
		}
	}
	if len(out) == 0 {
		return nil, nil
	}
	return out, nil
}

// descriptorPathLeaf resolves the final protobuf field and reports whether
// the path crossed a repeated/map container. Map selection keys resolve to
// the map value descriptor; [] and [*] resolve iteration/index elements.
func descriptorPathLeaf(message protoreflect.MessageDescriptor, path string) (protoreflect.FieldDescriptor, bool, error) {
	node := resolveNode{msg: message}
	belowContainer := false
	var field protoreflect.FieldDescriptor
	for _, component := range pathComps(path) {
		asElement := false
		switch {
		case node.container != nil:
			belowContainer = true
			container := node.container
			switch {
			case component == "[]":
				if container.IsMap() {
					field = container.MapKey()
				} else {
					field, asElement = container, true
				}
			case component == "[*]":
				if container.IsMap() {
					field = container.MapValue()
				} else {
					field, asElement = container, true
				}
			case container.IsMap():
				field = container.MapValue()
			default:
				field = nil
			}
		case node.msg != nil && !strings.HasPrefix(component, "["):
			field = node.msg.Fields().ByName(protoreflect.Name(component))
		default:
			field = nil
		}
		if field == nil {
			return nil, belowContainer, fmt.Errorf("component %q does not exist on its protobuf value", component)
		}
		_, node = stepValue(field, asElement)
	}
	return field, belowContainer, nil
}

func descriptorCELPathView(message protoreflect.MessageDescriptor, rootText, path string) (celtolean.ThisField, bool, error) {
	text := rootText
	var view celtolean.ThisField
	components := pathComps(path)
	for i, component := range components {
		if strings.HasPrefix(component, "[") {
			return celtolean.ThisField{}, false, nil
		}
		field := message.Fields().ByName(protoreflect.Name(component))
		if field == nil {
			return celtolean.ThisField{}, false, fmt.Errorf("component %q does not exist on its protobuf value", component)
		}
		// CEL map-select sugar appends an arbitrary key as if it were another
		// descriptor component (for example `labels.env`). Repeated/map element
		// views also depend on comprehension binders. The ordinary translator and
		// PathAttrs own those expressions; a static override would capture the
		// wrong value or reject a valid map key as an unknown message field.
		if field.IsList() || field.IsMap() {
			return celtolean.ThisField{}, false, nil
		}
		name := celtolean.ProtoFieldIdent(component)
		if i < len(components)-1 && field.Message() != nil {
			remaining := strings.Join(components[i+1:], ".")
			leaf, container, err := descriptorPathLeaf(field.Message(), remaining)
			if err != nil || container {
				return celtolean.ThisField{}, false, err
			}
			selected := fmt.Sprintf("__schema_value%d", i)
			inner, direct, err := descriptorCELPathView(field.Message(), selected, remaining)
			if err != nil || !direct {
				return celtolean.ThisField{}, direct, err
			}
			storage := text + "." + name
			pattern := "some " + selected
			if oneof := field.ContainingOneof(); oneof != nil && !oneof.IsSynthetic() {
				storage = text + "." + celtolean.LeanIdent(string(oneof.Name()))
				pattern = "some (." + name + " " + selected + ")"
			}
			return celtolean.ThisField{
				Text: "(match " + storage + " with | " + pattern + " => " + inner.Text + " | _ => " + descriptorDefaultText(leaf) + ")",
				Has:  "(match " + storage + " with | " + pattern + " => " + inner.Has + " | _ => false)",
			}, true, nil
		}
		if oneof := field.ContainingOneof(); oneof != nil && !oneof.IsSynthetic() {
			storage := text + "." + celtolean.LeanIdent(string(oneof.Name()))
			view = celtolean.ThisField{
				Text: "(match " + storage + " with | some (." + name + " value) => value | _ => " + descriptorDefaultText(field) + ")",
				Has:  storage + ".any (· matches ." + name + " _)",
			}
		} else {
			raw := text + "." + name
			view = celtolean.ThisField{Text: raw, Has: descriptorHasText(field, raw)}
			if field.HasPresence() {
				view.Text = "(" + raw + ".getD " + descriptorDefaultText(field) + ")"
				view.Has = raw + ".isSome"
			}
		}
		text = view.Text
		if i < len(components)-1 {
			if field.Kind() != protoreflect.MessageKind && field.Kind() != protoreflect.GroupKind {
				return celtolean.ThisField{}, false, fmt.Errorf("component %q is not a message and cannot be selected through", component)
			}
			message = field.Message()
		}
	}
	return view, true, nil
}

func descriptorCELPathFields(message protoreflect.MessageDescriptor, expression, root string, roots map[string]celtolean.ThisField) (map[string]celtolean.ThisField, error) {
	paths, err := celtolean.SelectPaths(expression)
	if err != nil {
		return nil, err
	}
	result := map[string]celtolean.ThisField{}
	for path := range paths {
		parts := pathComps(path)
		if len(parts) < 2 || strings.HasPrefix(parts[1], "[") {
			continue
		}
		field := message.Fields().ByName(protoreflect.Name(parts[0]))
		if field == nil || field.Message() == nil || field.IsMap() || field.IsList() {
			continue
		}
		if first, ok := roots[parts[0]]; ok {
			remaining := strings.Join(parts[1:], ".")
			leaf, container, err := descriptorPathLeaf(field.Message(), remaining)
			if err != nil || container {
				continue
			}
			inner, direct, err := descriptorCELPathView(field.Message(), first.Text, remaining)
			if err != nil {
				return nil, err
			}
			if direct {
				// Fix the result type before Lean elaborates nested matches.
				// Otherwise a zero in an absent branch can default to Nat.
				typ, err := scalarText(leaf.Kind(), leaf.Enum(), leaf.Message())
				if err != nil {
					return nil, err
				}
				result[path] = celtolean.ThisField{
					Text: "(if " + first.Has + " then " + inner.Text + " else " + descriptorDefaultText(leaf) + " : " + typ + ")",
					Has:  "(if " + first.Has + " then " + inner.Has + " else false)",
				}
			}
		} else {
			view, direct, err := descriptorCELPathView(message, root, path)
			if err != nil {
				return nil, err
			}
			if direct {
				result[path] = view
			}
		}
	}
	return result, nil
}

func descriptorDefaultText(field protoreflect.FieldDescriptor) string {
	switch field.Kind() {
	case protoreflect.StringKind:
		return `""`
	case protoreflect.BoolKind:
		return "false"
	case protoreflect.FloatKind, protoreflect.DoubleKind:
		return "0.0"
	case protoreflect.EnumKind:
		if zero := field.Enum().Values().ByNumber(0); zero != nil {
			return "." + celtolean.ProtoEnumIdent(string(zero.Name()))
		}
		// Match grpc-lean's zero for an imported enum without a named zero.
		return "(.«Unknown.Value» 0)"
	case protoreflect.MessageKind, protoreflect.GroupKind:
		// grpc-lean uses opaque partial defs for the message default and
		// for directly stored enums in its structure literal. Other fields
		// default to scalar zeros, empty collections or none. In particular,
		// nested messages stay absent, even for recursive descriptors.
		msg := field.Message()
		var defaults []string
		fields := msg.Fields()
		for i := 0; i < fields.Len(); i++ {
			f := fields.Get(i)
			if f.Kind() == protoreflect.EnumKind && !f.IsList() && !f.HasPresence() {
				name := celtolean.ProtoFieldIdent(string(f.Name()))
				defaults = append(defaults, name+" := "+descriptorDefaultText(f))
			}
		}
		return "({" + strings.Join(defaults, ", ") + "} : " + baseQualified(msg.FullName()) + ")"
	case protoreflect.BytesKind:
		return "_root_.ByteArray.empty"
	default:
		return "0"
	}
}

func descriptorFieldView(fd protoreflect.FieldDescriptor) celtolean.FieldView {
	if !fd.HasPresence() {
		// Validation rules such as required do not add a protobuf presence bit.
		// Type the projection independently of a guarded lookup so Lean need
		// not reduce the lookup while elaborating a projection such as toBits.
		receiver := baseQualified(fd.ContainingMessage().FullName())
		present := descriptorHasText(fd, "item."+celtolean.ProtoFieldIdent(string(fd.Name())))
		return celtolean.FieldView{ImplicitPresence: "(fun (item : " + receiver + ") => " + present + ")"}
	}
	view := celtolean.FieldView{Default: descriptorDefaultText(fd)}
	if group := fd.ContainingOneof(); group != nil && !group.IsSynthetic() {
		view.Oneof = string(group.Name())
	}
	return view
}

// Numeric zero for required and ignore-zero rules includes both signs.
func descriptorFloatZero(kind protoreflect.Kind, value string) string {
	if kind == protoreflect.FloatKind {
		value += ".toFloat"
	}
	return "Cel.floatEq " + value + " (Float.ofBits 0)"
}

func descriptorHasText(field protoreflect.FieldDescriptor, value string) string {
	switch {
	case field.IsList() || field.IsMap():
		return "!" + value + ".isEmpty"
	}
	switch field.Kind() {
	case protoreflect.StringKind:
		return "!" + value + ".isEmpty"
	case protoreflect.BytesKind:
		return value + ".size != 0"
	case protoreflect.BoolKind:
		return value
	case protoreflect.FloatKind, protoreflect.DoubleKind:
		// Protobuf reflection (and hence CEL has) distinguishes -0 from +0.
		return value + ".toBits != 0"
	case protoreflect.EnumKind:
		return value + ".toInt32 != 0"
	case protoreflect.MessageKind, protoreflect.GroupKind:
		return ""
	default:
		return value + " != 0"
	}
}

// validateDescriptorPath is stricter than resolvePaths' classification walk:
// method annotations are a new API and should fail in protoc with a useful
// path diagnostic instead of deferring a misspelled nested field to Lean
// elaboration. Map key selection remains open by design.
func validateDescriptorPath(path string, start resolveNode) error {
	node := start
	comps := pathComps(path)
	for i, comp := range comps {
		last := i == len(comps)-1
		var fd protoreflect.FieldDescriptor
		asElement := false
		switch {
		case node.container != nil:
			container := node.container
			switch {
			case comp == "[]":
				if container.IsMap() {
					fd = container.MapKey()
				} else {
					fd, asElement = container, true
				}
			case comp == "[*]":
				if container.IsMap() {
					fd = container.MapValue()
				} else {
					fd, asElement = container, true
				}
			case container.IsMap():
				fd = container.MapValue()
			}
		case node.msg != nil && !strings.HasPrefix(comp, "["):
			fd = node.msg.Fields().ByName(protoreflect.Name(comp))
		}
		if fd == nil {
			return fmt.Errorf("component %q does not exist on its protobuf value", comp)
		}
		_, node = stepValue(fd, asElement)
		if !last && node.msg == nil && node.container == nil {
			return fmt.Errorf("component %q is scalar and cannot be selected through", comp)
		}
	}
	return nil
}

// pathAttrsForField classifies `this` (and any deeper selects) for a
// field-level rule: this denotes the field value.
func pathAttrsForField(fd protoreflect.FieldDescriptor, cel string) (pathTypes, error) {
	return valuePathTypes(fd, cel, false)
}

// Element rules see a single repeated item, map key or map value. Resolve
// any message paths in the element just as for an ordinary field.
func valuePathTypes(fd protoreflect.FieldDescriptor, cel string, asElement bool) (pathTypes, error) {
	paths, err := celtolean.SelectPaths(cel)
	if err != nil {
		return pathTypes{}, err
	}
	var attrs pathTypes
	attr, node := stepValue(fd, asElement)
	if attr == celtolean.PathEnumInt && len(paths) > 0 {
		return pathTypes{}, fmt.Errorf("cannot select fields of the enum-typed value `this`")
	}
	if node.msg != nil || node.container != nil {
		err = attrs.resolve(paths, node, "")
	} else {
		attrs.record("", attr, nil)
	}
	return attrs, err
}

// scalarAttr preserves Boolean predicates and the numeric domains used for
// literal range checks and arithmetic widening.
var scalarAttr = map[protoreflect.Kind]celtolean.PathAttr{
	protoreflect.BoolKind:     celtolean.PathBool,
	protoreflect.StringKind:   celtolean.PathString,
	protoreflect.BytesKind:    celtolean.PathBytes,
	protoreflect.Int32Kind:    celtolean.PathInt32,
	protoreflect.Sint32Kind:   celtolean.PathInt32,
	protoreflect.Sfixed32Kind: celtolean.PathInt32,
	protoreflect.Int64Kind:    celtolean.PathInt64,
	protoreflect.Sint64Kind:   celtolean.PathInt64,
	protoreflect.Sfixed64Kind: celtolean.PathInt64,
	protoreflect.Uint32Kind:   celtolean.PathUInt32,
	protoreflect.Fixed32Kind:  celtolean.PathUInt32,
	protoreflect.Uint64Kind:   celtolean.PathUInt64,
	protoreflect.Fixed64Kind:  celtolean.PathUInt64,
	protoreflect.FloatKind:    celtolean.PathFloat,
	protoreflect.DoubleKind:   celtolean.PathDouble,
}

// resolveNode is a position while walking a path: either a message, or a
// container field (a repeated field, or a map — whose next path component is
// a literal key, `[]` for its keys, or `[*]` for its values).
type resolveNode struct {
	msg       protoreflect.MessageDescriptor
	container protoreflect.FieldDescriptor
}

// pathComps splits a path into components: field names / map keys, plus the
// container descents `[]` (iteration element) and `[*]` (index result), which
// attach without a dot (`items[].qty`).
func pathComps(p string) []string {
	var out []string
	for i := 0; i < len(p); {
		switch p[i] {
		case '.':
			i++
		case '[':
			j := strings.IndexByte(p[i:], ']')
			if j < 0 {
				return append(out, p[i:])
			}
			out = append(out, p[i:i+j+1])
			i += j + 1
		default:
			j := strings.IndexAny(p[i:], ".[")
			if j < 0 {
				return append(out, p[i:])
			}
			out = append(out, p[i:i+j])
			i += j
		}
	}
	return out
}

// joinPath appends a component to a path prefix the way celtolean spells it.
func joinPath(prefix, comp string) string {
	if strings.HasPrefix(comp, "[") {
		return prefix + comp
	}
	if prefix == "" {
		return comp
	}
	return prefix + "." + comp
}

// stepValue classifies the value a field descriptor denotes and returns the
// position to continue the walk from. asElement views a repeated field as one
// of its elements (reached through `[]` / `[*]`) rather than as the container.
func stepValue(fd protoreflect.FieldDescriptor, asElement bool) (celtolean.PathAttr, resolveNode) {
	if !asElement && fd.IsMap() {
		return celtolean.PathMapSelect, resolveNode{container: fd}
	}
	if !asElement && fd.IsList() {
		return celtolean.PathArray, resolveNode{container: fd}
	}
	switch fd.Kind() {
	case protoreflect.MessageKind, protoreflect.GroupKind:
		// A proto3 optional field's synthetic oneof has no storage of its
		// own. The generated field is the same Option as for a plain message.
		group := fd.ContainingOneof()
		if !asElement && fd.HasPresence() && !fd.ContainingMessage().IsMapEntry() &&
			(group == nil || group.IsSynthetic()) && !strings.HasPrefix(string(fd.Message().FullName()), "google.protobuf.") {
			return celtolean.PathMessageField, resolveNode{msg: fd.Message()}
		}
		return celtolean.PathMessage, resolveNode{msg: fd.Message()}
	case protoreflect.EnumKind:
		return celtolean.PathEnumInt, resolveNode{}
	default:
		return scalarAttr[fd.Kind()], resolveNode{}
	}
}

func (attrs *pathTypes) resolve(paths map[string]bool, start resolveNode, root string) error {
	sorted := make([]string, 0, len(paths))
	for p := range paths {
		sorted = append(sorted, p)
	}
	sort.Strings(sorted)

	// Whole-collection operations such as `this == [1]` and `1 in this.ids`
	// consume elements without an explicit index or comprehension in the AST.
	recordElements := func(path string, container protoreflect.FieldDescriptor) {
		if container == nil {
			return
		}
		iter, index := container, container
		if container.IsMap() {
			iter, index = container.MapKey(), container.MapValue()
		}
		attr, node := stepValue(iter, true)
		attrs.record(celtolean.IterElem(path), attr, node.msg)
		attr, node = stepValue(index, true)
		attrs.record(celtolean.IndexElem(path), attr, node.msg)
	}
	recordElements(root, start.container)
	if start.msg != nil {
		attrs.record(root, celtolean.PathMessage, start.msg)
	} else if start.container != nil {
		attr, _ := stepValue(start.container, false)
		attrs.record(root, attr, nil)
	}
	for _, path := range sorted {
		comps := pathComps(path)
		node := start
		prefix := root
		for i, comp := range comps {
			last := i == len(comps)-1
			withComp := joinPath(prefix, comp)

			// The field descriptor of the value this component denotes.
			var fd protoreflect.FieldDescriptor
			asElement := false
			switch {
			case node.container != nil:
				c := node.container
				switch {
				case comp == "[]":
					// Iteration: a repeated field's elements, a map's keys.
					if c.IsMap() {
						fd = c.MapKey()
					} else {
						fd, asElement = c, true
					}
				case comp == "[*]":
					// Indexing: a repeated field's elements, a map's values.
					if c.IsMap() {
						fd = c.MapValue()
					} else {
						fd, asElement = c, true
					}
				case c.IsMap():
					fd = c.MapValue() // selection sugar: comp is a literal key
				}
			case node.msg != nil && !strings.HasPrefix(comp, "["):
				fd = node.msg.Fields().ByName(protoreflect.Name(comp))
			}
			if fd == nil {
				// Unknown field, or a descent CEL itself rejects (indexing a
				// message, selecting a field of a list). Left unclassified:
				// head checks and Lean elaboration cover those.
				break
			}

			attr, next := stepValue(fd, asElement)
			// Select from the actual receiver, not a static path substitution:
			// a comprehension variable or a guarded lookup has its own scope.
			if node.msg != nil {
				if attrs.views == nil {
					attrs.views = map[string]celtolean.FieldView{}
				}
				attrs.views[withComp] = descriptorFieldView(fd)
			}
			recordElements(withComp, next.container)
			if attr == celtolean.PathEnumInt && !last {
				return fmt.Errorf("path this.%s selects through the enum-typed field %q", path, comp)
			}
			// Map fields are marked wherever they occur (the selection sugar
			// fires on intermediate hops); everything else only as a leaf.
			if attr != 0 && (last || attr == celtolean.PathMapSelect) {
				attrs.record(withComp, attr, next.msg)
			}
			if next.msg == nil && next.container == nil && !last {
				break // scalar leaf selected further: CEL type error
			}
			node = next
			prefix = withComp
		}
	}
	return nil
}
