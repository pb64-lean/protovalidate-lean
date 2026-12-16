package celtolean

// Descriptor paths give the Lean storage widths of protobuf scalars. CEL
// evaluates signed and unsigned integers at 64 bits and floats at double
// precision. A bare Lean numeral inferred at the storage type can wrap
// silently, so direct reads are range-checked and computed values widened.

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"
)

// valueType is shared by descriptor discovery, translation and certification.
// A sequence has an element, a map also has a key. Discovery tracks every
// possible descriptor path in this tree, then translation supplies the
// checked storage types and projects them to CEL widths at computed joins.
type valueType struct {
	key, elem *valueType
	paths     []string
	direct    bool // only an unmodified path permits a static PathFields override

	view     *FieldView // storage of this field on its parent message
	dom      *numDom
	scalar   PathAttr // known non-numeric scalar
	message  string   // full protobuf type name, if known
	enum     bool
	sequence PathAttr // PathArray or PathList. Sparse paths can supply elem alone.
	open     bool     // only the absent key or element of an empty literal
}

func arrayOf(elem valueType) valueType    { return valueType{sequence: PathArray, elem: &elem} }
func mapOf(key, elem valueType) valueType { return valueType{key: &key, elem: &elem} }

func (v valueType) isSequence() bool {
	return v.key == nil && v.sequence != 0
}

func (p piece) asArray() piece {
	if p.sequence == PathList {
		p.text, p.prec, p.sequence = p.at(precApp+1)+".toArray", precAtom, PathArray
	}
	return p
}

func (v valueType) isMessage() bool {
	return v.scalar == PathMessage || v.scalar == PathMessageField ||
		v.scalar == PathTimestamp || v.scalar == PathDuration
}

func timeResult(op string, l, r PathAttr) PathAttr {
	switch op {
	case "+":
		if l == PathDuration && r == PathDuration {
			return PathDuration
		}
		if l == PathTimestamp && r == PathDuration || l == PathDuration && r == PathTimestamp {
			return PathTimestamp
		}
	case "-":
		if l == PathTimestamp && r == PathDuration {
			return PathTimestamp
		}
		if l == PathTimestamp && r == PathTimestamp || l == PathDuration && r == PathDuration {
			return PathDuration
		}
	}
	return 0
}

func (v valueType) indexed() valueType {
	if v.elem != nil {
		return *v.elem
	}
	return valueType{}
}

func (v valueType) iterated() valueType {
	if v.key != nil {
		return *v.key
	}
	return v.indexed()
}

// A join is computed even if only one alternative has a descriptor. Merge
// keys and elements independently: an empty literal can leave holes at any
// depth, while its key or another field already has a known origin.
func mergeTypes(a, b valueType) valueType {
	merge := func(l, r *valueType) *valueType {
		if l == nil {
			return r
		}
		if r == nil {
			return l
		}
		child := mergeTypes(*l, *r)
		return &child
	}
	out := valueType{
		key: merge(a.key, b.key), elem: merge(a.elem, b.elem),
		dom: cmp.Or(a.dom, b.dom), scalar: cmp.Or(a.scalar, b.scalar),
		message: cmp.Or(a.message, b.message), view: cmp.Or(a.view, b.view),
		enum: a.enum || b.enum, sequence: cmp.Or(a.sequence, b.sequence),
		open:  a.open && b.open,
		paths: slices.Clone(a.paths),
	}
	for _, path := range b.paths {
		if !slices.Contains(out.paths, path) {
			out.paths = append(out.paths, path)
		}
	}
	return out
}

// An empty literal can take its element type from a sibling. A real
// expression with missing descriptor information must never do so.
func (v valueType) resolved() bool {
	return v.carrier() != "" &&
		(v.key == nil || v.key.open || v.key.resolved()) &&
		(v.elem == nil || v.elem.open || v.elem.resolved())
}

// Build the recursive types once from the sparse descriptor paths. [] and
// [*] name the same element for arrays, but distinct key/value types for maps.
func descriptorTypes(attrs map[string]PathAttr, messages map[string]string, selected map[string]bool) map[string]*valueType {
	if len(attrs) == 0 {
		return nil
	}
	// Intern fields by their parent node so rows[].count and rows[*].count
	// agree even if only one spelling was supplied.
	type field struct {
		parent *valueType
		name   string
	}
	fields := make(map[field]*valueType)
	nodes := map[string]*valueType{"": {}}
	var node func(string) *valueType
	node = func(path string) *valueType {
		if existing := nodes[path]; existing != nil {
			return existing
		}
		parent, iter := strings.CutSuffix(path, "[]")
		if !iter {
			parent, _ = strings.CutSuffix(path, "[*]")
		}
		var v *valueType
		if parent != path {
			container := node(parent)
			// Discovery follows both arms of a conditional. An index into the
			// result cannot turn a known leaf of either arm into a collection.
			if container == nil || container.dom != nil || container.scalar != 0 {
				return nil
			}
			if iter && container.key != nil {
				v = container.key
			} else {
				if container.elem == nil {
					container.elem = &valueType{}
				}
				v = container.elem
			}
		} else {
			i := strings.LastIndexByte(path, '.')
			owner := node(path[:max(i, 0)])
			if owner == nil {
				return nil
			}
			if owner.key != nil {
				v = owner.elem // map selection sugar
			} else {
				f := field{owner, path[i+1:]}
				if fields[f] == nil {
					fields[f] = &valueType{}
				}
				v = fields[f]
			}
		}
		nodes[path] = v
		return v
	}
	// Parents precede children by structural depth, since [] and [*] have
	// different byte lengths. In particular a map must exist before its key.
	depth := func(path string) int {
		n := strings.Count(path, "[") + strings.Count(path, ".")
		if path != "" && path[0] != '[' {
			n++
		}
		return n
	}
	paths := slices.SortedFunc(maps.Keys(attrs), func(a, b string) int { return cmp.Compare(depth(a), depth(b)) })
	for _, path := range paths {
		v, attr := node(path), attrs[path]
		if v == nil {
			continue
		}
		if attr == PathMapSelect && v.key == nil {
			v.key, v.elem = &valueType{}, &valueType{}
		}
		v.dom, v.enum = attr.domain(), attr == PathEnumInt
		switch attr {
		case PathMessage, PathMessageField:
			v.scalar, v.message = attr, messages[path]
			switch v.message {
			case "google.protobuf.Duration":
				v.scalar = PathDuration
			case "google.protobuf.Timestamp":
				v.scalar = PathTimestamp
			}
		case PathBool, PathString, PathBytes, PathOption, PathDuration, PathTimestamp:
			v.scalar = attr
		case PathList, PathArray:
			v.sequence = attr
			if v.elem == nil {
				v.elem = &valueType{}
			}
		}
	}
	for path := range selected {
		node(path)
	}
	return nodes
}

func (p piece) typed(v valueType) piece {
	p.valueType = v
	if v.enum {
		p.text, p.prec = p.at(precApp+1)+".toInt32", precAtom
		p.enum = false
	}
	if v.scalar == PathBool {
		p.kind = kBool
	}
	return p
}

// Keep direct protobuf reads at their declared width for descriptor range
// checks. A computed collection exposes its scalars at CEL width, regardless
// of how many containers the value passed through.
func (t *translator) element(p piece, v valueType, direct bool) piece {
	p = p.typed(v)
	if direct {
		return p
	}
	return t.widen(p)
}

// numDom is the numeric domain of a proto-typed value: the Lean type its
// occurrences elaborate at, plus the CEL-visible width.
type numDom struct {
	lean     string // Lean type name (for diagnostics)
	proto    string // proto kind family (for diagnostics)
	bits     int
	unsigned bool
	float    bool
}

var (
	domI32 = &numDom{lean: "Int32", proto: "int32", bits: 32}
	domI64 = &numDom{lean: "Int64", proto: "int64", bits: 64}
	domU32 = &numDom{lean: "UInt32", proto: "uint32", bits: 32, unsigned: true}
	domU64 = &numDom{lean: "UInt64", proto: "uint64", bits: 64, unsigned: true}
	domF32 = &numDom{lean: "Float32", proto: "float", bits: 32, float: true}
	domF64 = &numDom{lean: "Float", proto: "double", bits: 64, float: true}
)

// domain is the numeric domain a path attribute implies (nil when the
// attribute carries no numeric typing). Enum-typed values are compared as
// integers through the generated `.toInt32` view, so they inherit Int32.
func (a PathAttr) domain() *numDom {
	switch a {
	case PathEnumInt:
		return domI32
	case PathInt32:
		return domI32
	case PathInt64:
		return domI64
	case PathUInt32:
		return domU32
	case PathUInt64:
		return domU64
	case PathFloat:
		return domF32
	case PathDouble:
		return domF64
	}
	return nil
}

// maxFloat32 is the largest finite Float32; a double literal beyond it rounds
// to an infinity when elaborated against a `float` field.
const maxFloat32 = 3.4028234663852886e+38

func (d *numDom) minInt() int64 {
	if d.unsigned {
		return 0
	}
	return -1 << (d.bits - 1)
}

func (d *numDom) maxInt() int64 {
	if d.unsigned {
		if d.bits >= 64 {
			return -1 // unused: callers compare unsigned values via maxUint
		}
		return int64(1)<<d.bits - 1
	}
	return int64(1)<<(d.bits-1) - 1
}

func (d *numDom) maxUint() uint64 {
	if d.unsigned {
		if d.bits >= 64 {
			return ^uint64(0)
		}
		return uint64(1)<<d.bits - 1
	}
	return uint64(d.maxInt())
}

// accepts reports whether a CEL numeric literal elaborates faithfully against
// this domain. CEL evaluates the comparison at its own (64-bit / double)
// width; Lean elaborates the literal *at the field's type*, so anything
// outside the domain would silently wrap.
func (d *numDom) accepts(n *constNum) error {
	if d == nil || n == nil {
		return nil
	}
	switch n.kind {
	case constInt:
		if d.float {
			return nil // int literal against a float field: widened exactly
		}
		if n.i < 0 && d.unsigned {
			return fmt.Errorf("negative literal %d cannot be represented by the unsigned %s field "+
				"(Lean would elaborate it as %s, wrapping to a large positive value)", n.i, d.proto, d.lean)
		}
		if n.i < d.minInt() || (n.i >= 0 && uint64(n.i) > d.maxUint()) {
			return d.outOfRange(fmt.Sprintf("%d", n.i))
		}
	case constUint:
		if d.float {
			return nil
		}
		if n.u > d.maxUint() {
			return d.outOfRange(fmt.Sprintf("%du", n.u))
		}
	case constDouble:
		if !d.float {
			return nil // double literal against an int field: a CEL type error
		}
		if d.bits == 32 && (n.d > maxFloat32 || n.d < -maxFloat32) {
			return fmt.Errorf("literal %g is outside the finite range of the `float` field's Lean type Float32 "+
				"(±%g); it would elaborate to an infinity, while CEL compares in double precision", n.d, maxFloat32)
		}
	}
	return nil
}

func (d *numDom) outOfRange(lit string) error {
	if d.unsigned {
		return fmt.Errorf("literal %s is outside the domain of the %s value it is used with "+
			"(%s: 0 … %d); CEL compares at 64-bit width, but Lean elaborates the literal at the field's "+
			"type, where it would wrap", lit, d.proto, d.lean, d.maxUint())
	}
	return fmt.Errorf("literal %s is outside the domain of the %s value it is used with "+
		"(%s: %d … %d); CEL compares at 64-bit width, but Lean elaborates the literal at the field's "+
		"type, where it would wrap", lit, d.proto, d.lean, d.minInt(), d.maxInt())
}

// widen lifts a 32-bit proto scalar to the width CEL actually computes at, so
// arithmetic on it (and its overflow guard) is CEL-exact instead of
// conservatively 32-bit, and so a `float` field is compared at the double
// precision CEL uses. Values already at CEL width and untyped fragments pass
// through.
func (t *translator) widen(p piece) piece {
	if p.sizeTerm {
		p.text = "Int64.ofNat " + p.at(precApp+1)
		p.prec, p.dom, p.sizeTerm = precApp, domI64, false
	}
	d := p.dom
	if d == nil || d.bits != 32 {
		return p
	}
	conv, to := ".toInt64", domI64
	switch {
	case d.float:
		conv, to = ".toFloat", domF64
	case d.unsigned:
		conv, to = ".toUInt64", domU64
	}
	return piece{
		text:       p.at(precApp+1) + conv,
		prec:       precAtom,
		kind:       p.kind,
		guards:     p.guards,
		noArithErr: p.noArithErr,
		valueType:  valueType{dom: to},
	}
}

// normalize projects stored values into their CEL carriers. A comparison
// additionally supplies the other operand so unlike numeric families can
// meet losslessly at any depth, without changing ordinary arithmetic.
func (t *translator) normalize(p piece) piece {
	return t.project(p, valueType{})
}

func (t *translator) project(p piece, other valueType) piece {
	if p.elem == nil {
		p = t.widen(p)
		if mixedDomains(p.dom, other.dom) {
			p.text, p.prec = "Cel.Numeric.of"+p.dom.lean+" "+p.at(precApp+1), precApp
		}
		return p
	}
	p = p.asArray()
	binder := "v"
	if p.key != nil {
		binder = "_ v"
		key := t.widen(atom("p.1", kTerm).typed(*p.key))
		// Int is a lossless, hashable common carrier for comparing
		// signed map keys against unsigned keys.
		if other.key != nil && mixedDomains(key.dom, other.key.dom) {
			if key.dom.unsigned {
				key.text = "Int.ofNat " + key.text + ".toNat"
			} else {
				key.text += ".toInt"
			}
		}
		if key.text != "p.1" {
			elem := t.project(atom("p.2", kTerm).typed(*p.elem), other.indexed())
			p.text = "Std.HashMap.ofList (" + p.at(precApp+1) + ".toList.map (fun p => (" + key.text + ", " + elem.text + ")))"
			p.prec, p.valueType = precApp, mapOf(key.valueType, elem.valueType)
			return p
		}
	}
	elem := t.project(atom("v", kTerm).typed(*p.elem), other.indexed())
	if elem.text != "v" {
		p.text, p.prec = p.at(precApp+1)+".map (fun "+binder+" => "+elem.text+")", precApp
	}
	p.elem = &elem.valueType
	return p
}

func mixedDomains(a, b *numDom) bool {
	return a != nil && b != nil && (a.float != b.float || a.unsigned != b.unsigned)
}

// dyn preserves the operand's Lean type. A conditional or collection needs
// one carrier at every level, including map keys. An empty literal leaves
// its element type open for the other operand to supply.
func checkCarriers(context string, a, b valueType) error {
	if a.dom != nil && b.dom != nil && a.dom != b.dom {
		return fmt.Errorf("unsupported: CEL %s requires matching numeric types, got %s and %s", context, a.dom.lean, b.dom.lean)
	}
	if x, y := a.carrier(), b.carrier(); x != "" && y != "" && x != y {
		return fmt.Errorf("unsupported: CEL %s requires matching types, got %s and %s", context, x, y)
	}
	if a.message != "" && b.message != "" && a.message != b.message {
		return fmt.Errorf("unsupported: CEL %s requires matching message types, got %s and %s", context, a.message, b.message)
	}
	if a.key != nil && b.key != nil {
		if err := checkCarriers(context, *a.key, *b.key); err != nil {
			return err
		}
	}
	if a.elem != nil && b.elem != nil {
		return checkCarriers(context, *a.elem, *b.elem)
	}
	return nil
}

func (v valueType) carrier() string {
	if v.dom != nil {
		return v.dom.lean
	}
	switch v.scalar {
	case PathBool:
		return "Bool"
	case PathMessage, PathMessageField:
		return "message"
	case PathDuration:
		return "Cel.Duration"
	case PathTimestamp:
		return "Cel.Timestamp"
	case PathString:
		return "String"
	case PathBytes:
		return "ByteArray"
	case PathOption:
		return "Option"
	case pathNull:
		return "null"
	}
	if v.key != nil {
		return "Std.HashMap"
	}
	if v.elem != nil {
		return "Array"
	}
	return ""
}

// The empty comparator means native equality suffices. Arrays retain
// propositional equality in this case. Maps always compare by key, never
// by the internal bucket layout. Float comparisons use IEEE semantics.
func collectionComparator(a, b valueType) string {
	if a.elem == nil && b.elem == nil {
		if mixedDomains(a.dom, b.dom) {
			return "Cel.Numeric.equal"
		}
		if a.dom == domF64 || b.dom == domF64 {
			return "Cel.floatEq"
		}
		return ""
	}
	equal := collectionComparator(a.indexed(), b.indexed())
	if a.key != nil || b.key != nil {
		if equal == "" {
			equal = "(· == ·)"
		}
		return "(Cel.mapEqBy " + equal + ")"
	}
	if equal == "" {
		return ""
	}
	return "(fun xs ys => Array.isEqv xs ys " + equal + ")"
}

func (t *translator) comparableCollections(l, r piece) (piece, piece, string) {
	l, r = t.project(l, r.valueType), t.project(r, l.valueType)
	return l, r, collectionComparator(l.valueType, r.valueType)
}

// widenFloat lifts a `float` value to `Float` before it meets anything
// numeric. Unlike the integer widening, which unifyWidth applies only when two
// typed operands must meet, this is unconditional: CEL evaluates every numeric
// operation on a `float` field at double precision, and a double literal is
// generally *not* representable in Float32. `this == 1.1` on a `float` field
// is satisfiable in Float32 (by the Float32 nearest 1.1) and unsatisfiable in
// CEL — so without widening the kernel could prove a proposition whose CEL
// evaluation is false. Float32 → Float is exact, so widening only removes the
// rounding, never introduces one.
func (t *translator) widenFloat(p piece) piece {
	if p.dom != domF32 {
		return p
	}
	return t.widen(p)
}

// numericValue fixes a constant's Lean type where there is no field to infer
// it from, or inferring from another branch would narrow it. Computed values
// already carry their domain. Floating literals use Float.ofBits directly.
func (t *translator) numericValue(p piece) piece {
	p = t.widen(p)
	if p.num == nil || p.dom != nil {
		return p
	}
	switch p.num.kind {
	case constInt:
		p.dom = domI64
	case constUint:
		p.dom = domU64
	case constDouble:
		p.dom = domF64
		return p
	}
	p.text, p.prec = "("+p.text+" : "+p.dom.lean+")", precAtom
	return p
}

// unifyWidth makes two comparable proto scalars elaborate at a common Lean
// type by widening the narrower one (CEL compares int32 and int64, or float
// and double, fields directly; Lean's fixed-width types would not unify).
// Mixed signedness is a Lean type error either way and is left alone.
func (t *translator) unifyWidth(l, r piece) (piece, piece) {
	if l.sizeTerm && r.dom != nil {
		l = t.widen(l)
	}
	if r.sizeTerm && l.dom != nil {
		r = t.widen(r)
	}
	if l.dom == nil || r.dom == nil || l.dom == r.dom {
		return l, r
	}
	if l.dom.float != r.dom.float || l.dom.unsigned != r.dom.unsigned {
		return l, r
	}
	if l.dom.bits < r.dom.bits {
		return t.widen(l), r
	}
	if r.dom.bits < l.dom.bits {
		return l, t.widen(r)
	}
	return l, r
}

// numericFamily preserves the CEL literal's own type. In particular an integer
// literal meeting a double must not first round to that double's precision.
func numericFamily(p piece) string {
	if p.sizeTerm {
		return "Int64"
	}
	if p.num != nil {
		switch p.num.kind {
		case constInt:
			return "Int64"
		case constUint:
			return "UInt64"
		case constDouble:
			return "Float"
		}
	}
	if p.dom != nil {
		if p.dom.float {
			return "Float"
		}
		if p.dom.unsigned {
			return "UInt64"
		}
		return "Int64"
	}
	return ""
}

func (t *translator) exactNumeric(p piece, family string) string {
	return "(Cel.Numeric.of" + family + " " + t.numericValue(p).at(precApp+1) + ")"
}

// mixedComparison is selected only when both source scalar families are known
// and differ. The helper applies the pinned CEL mixed-type comparison rules;
// ordinary homogeneous operations retain their native implementation.
func (t *translator) mixedComparison(operation string, left, right piece) (piece, bool) {
	lf, rf := numericFamily(left), numericFamily(right)
	if lf == "" || rf == "" || lf == rf {
		return piece{}, false
	}
	l, r := t.exactNumeric(left, lf), t.exactNumeric(right, rf)
	out := piece{text: "Cel.Numeric." + operation + " " + l + " " + r,
		prec: precApp, kind: kBool, guards: mergeGuards(left, right)}
	if operation != "equal" {
		out.guards = append(out.guards, t.newGuard("Cel.Numeric.orderOk "+l+" "+r))
	}
	return out, true
}

// arithDom is the domain of an arithmetic result: the operands' common domain
// (a literal operand carries none and inherits the other's), or unknown when
// they disagree.
func arithDom(l, r piece) *numDom {
	switch {
	case l.dom == nil:
		return r.dom
	case r.dom == nil:
		return l.dom
	case l.dom == r.dom:
		return l.dom
	}
	return nil
}

// checkLiterals rejects numeric literals that fall outside the domain of the
// typed operand they meet. Both directions are checked (`this < 3e9` and
// `3e9 < this`), as are list/map literals on the right of `in`.
//
// The Float32 branch of accepts is a backstop: every site that lets a literal
// meet a `float` value widens it to `Float` first (widenFloat), so the value's
// domain is `double` by the time the check runs. It fires only if some path
// forgot to widen — better a generation error than a silently rounded literal.
func (t *translator) checkLiterals(l, r piece) error {
	for _, pair := range [2][2]piece{{l, r}, {r, l}} {
		v, lit := pair[0], pair[1]
		if v.dom == nil {
			continue
		}
		if err := v.dom.accepts(lit.num); err != nil {
			return err
		}
		for _, n := range lit.nums {
			if err := v.dom.accepts(n); err != nil {
				return err
			}
		}
	}
	return nil
}
