// Package celtolean translates CEL expressions (as used by protovalidate
// custom constraints) into Lean 4 propositions suitable for subtype
// refinements: the CEL expression `this.size() <= 100` becomes the Lean
// proposition `x.size ≤ 100`, for use as `{ x : String // x.size ≤ 100 }`.
//
// Design notes:
//
//   - Parsing uses the official cel-go parser with macro expansion disabled,
//     so `l.all(i, p)` arrives as an ordinary call and can be rendered as the
//     idiomatic `∀ i ∈ l, p` rather than a comprehension loop.
//   - Callers can supply descriptor-derived path attributes. They determine
//     Boolean predicates, enum views and numeric widening. Where the CEL
//     expression fixes a numeric type independently of a field, the translator
//     preserves it explicitly instead of relying on Lean numeral defaults.
//   - The emitted proposition is compositional at CEL granularity: CEL
//     operators map to the corresponding Lean connectives/relations, and CEL
//     library calls map to the equivalent Lean function on the base type
//     (with small shims from Protovalidate.Cel where core Lean lacks a
//     counterpart, e.g. Cel.matches).
//
// Base types follow grpc-lean's protobuf codegen: Int32/Int64/UInt32/UInt64,
// Float/Float32, Bool, String, ByteArray, Array α for repeated,
// Std.HashMap κ ν for maps, Option α for explicit-presence fields, and
// generated inductives/structures for enums/messages with verbatim snake_case
// field names. Notably the fixed-width integer types make Lean's / and %
// agree exactly with CEL's Go semantics (truncation toward zero).
package celtolean

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"

	"github.com/google/cel-go/common"
	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/operators"
	"github.com/google/cel-go/common/types"
	"github.com/google/cel-go/parser"
)

// Options configures a translation.
type Options struct {
	// Var is the Lean expression substituted for the CEL identifier `this`.
	// Defaults to "x". A simple identifier is treated as a renameable binder:
	// if the expression itself uses the chosen name (e.g. a comprehension
	// variable), a fresh name x_1, x_2, ... is picked instead. A dotted
	// projection (e.g. "b.name", as used by codegen for field constraints
	// checked against a message binding) is fixed; comprehension variables
	// that would capture its root identifier are renamed instead.
	Var string

	// FixedVar keeps a binder supplied by the surrounding declaration.
	// Comprehension variables that would capture it are renamed instead.
	FixedVar bool

	// ThisFields switches to message/struct-field mode: `this` may only occur
	// as the operand of a field selection (or has(this.f)), and `this.f` is
	// replaced by the mapped Lean text (e.g. "name" → "name.val" for a
	// subtype-typed sibling field). Used to state message-level CEL rules as
	// structure proof fields and validate-time conditions over field
	// bindings. Selecting a field absent from the map is an error, as is any
	// other use of `this`.
	ThisFields map[string]ThisField

	// PathFields supplies exact value-or-default and presence renderings for
	// deeper `this`-rooted select paths. It extends ThisFields beyond the
	// synthetic first hop; method-policy codegen uses it for paths such as
	// `this.request.optional_id` and oneof members, whose protobuf CEL value is
	// not the raw Option/sum field stored by the Lean base message.
	PathFields map[string]ThisField

	// FieldViews describes protobuf field storage independently of the
	// receiver expression, including comprehension variables and lookups.
	FieldViews map[string]FieldView

	// PathAttrs supplies proto-descriptor knowledge for value paths rooted
	// at `this` (dotted CEL paths, "" denoting `this` itself), letting the
	// otherwise type-free translation handle constructs whose Lean rendering
	// depends on the proto type: enum-typed values (CEL treats them as ints;
	// the generated inductive needs its `.toInt32` view), map selection sugar
	// (`m.key`, which must become guarded indexing), and the numeric domains
	// that make literal range checking and CEL-exact arithmetic possible
	// (see domain.go).
	//
	// A path may descend into a container: `IterElem(p)` names what a
	// comprehension over `p` binds (a repeated field's elements, a map's
	// keys) and `IndexElem(p)` names what `p[i]` yields (a repeated field's
	// elements, a map's values). Those keys type comprehension binders and
	// indexed values, which are otherwise unclassified. Paths compose:
	// `this.all(o, o.qty > 5)` on a repeated message field asks for
	// `"[].qty"`.
	PathAttrs map[string]PathAttr

	// MessageTypes gives the fully qualified protobuf type names for
	// message-valued paths, including repeated elements and map values.
	// Distinct message types cannot inhabit a single Lean conditional.
	MessageTypes map[string]string
}

// IterElem builds the PathAttrs key for the value a comprehension over `path`
// binds: a repeated field's element type, a map's key type.
func IterElem(path string) string { return path + "[]" }

// IndexElem builds the PathAttrs key for the value `path[i]` yields: a
// repeated field's element type, a map's value type.
func IndexElem(path string) string { return path + "[*]" }

// PathAttr classifies a select path for PathAttrs.
type PathAttr int

const (
	// PathEnumInt marks an enum-typed value: the emitted text gains the
	// generated enum's `.toInt32` view, matching CEL's enum-as-int semantics.
	PathEnumInt PathAttr = iota + 1
	// PathMapSelect marks a map-typed value: CEL selection sugar on it
	// (`m.key`) is emitted as guarded indexing `m["key"]` (CEL errors on a
	// missing key, so the guard makes the proposition false).
	PathMapSelect
	// The numeric domains: the proto scalar kind of the value, which fixes
	// the Lean type its literals elaborate against and the width CEL
	// arithmetic on it must be performed at.
	PathInt32  // int32, sint32, sfixed32
	PathInt64  // int64, sint64, sfixed64
	PathUInt32 // uint32, fixed32
	PathUInt64 // uint64, fixed64
	PathFloat  // float  (Lean Float32)
	PathDouble // double (Lean Float)
	PathMessage
	PathBool  // bool (Lean Bool, usable directly as a predicate)
	PathList  // Lean List, normalized to the Array used for CEL literals
	PathArray // repeated field, including elements without a scalar attribute
	PathString
	PathBytes
	PathMessageField // generated Option field whose message has explicit structure defaults
	PathOption       // Lean Option, distinct from a protobuf value-or-default view
	pathNull         // CEL null literal, including through dyn()
	PathDuration     // Cel.Duration (google.protobuf.Duration)
	PathTimestamp    // Cel.Timestamp (google.protobuf.Timestamp)
)

// FieldView describes a protobuf field on a base message. Implicit fields
// store the value directly. Options and oneofs provide a default payload.
type FieldView struct {
	Default          string
	Oneof            string
	ImplicitPresence string // Lean predicate on the base message for a directly stored field
}

func (v FieldView) value(receiver, name string) string {
	if v.Oneof != "" {
		return "(match " + receiver + "." + leanIdent(v.Oneof) + " with | some (." + ProtoFieldIdent(name) + " item) => item | _ => " + v.Default + ")"
	}
	raw := receiver + "." + ProtoFieldIdent(name)
	if v.ImplicitPresence != "" {
		return raw
	}
	return "(" + raw + ".getD " + v.Default + ")"
}

func (v FieldView) presence(receiver, name string) string {
	if v.Oneof != "" {
		return "(" + receiver + "." + leanIdent(v.Oneof) + ".any (· matches ." + ProtoFieldIdent(name) + " _))"
	}
	if v.ImplicitPresence != "" {
		return "(" + v.ImplicitPresence + " " + receiver + ")"
	}
	return receiver + "." + ProtoFieldIdent(name) + ".isSome"
}

// ThisField describes how a message field is reachable in ThisFields mode.
type ThisField struct {
	// Text is the Lean expression for the field's value (atomic, e.g.
	// "name.val").
	Text string
	// Has is the Bool-valued Lean expression deciding CEL has(this.f) for
	// the field, encoding the field's actual presence semantics (isSome,
	// non-default, non-empty, oneof case test). Empty means has() is not
	// supported for the field.
	Has string
}

// Result is a translated expression.
type Result struct {
	// Source is the original unoptimized parse tree for proof-side semantics.
	Source *SourceDescription `json:"source,omitempty"`
	// Lean is the emitted Lean expression.
	Lean string `json:"lean"`
	// Var is the binder name actually used for `this` (post collision-avoidance).
	Var string `json:"var"`
	// Kind is "prop", "bool", or "term". Both "prop" and "bool" are valid
	// subtype refinement bodies (Bool coerces to Prop); "term" means the CEL
	// expression was not boolean-valued.
	Kind string `json:"kind"`
	// Prec is the Lean precedence of the expression's outermost syntax;
	// callers embedding the text as an operand (e.g. conjoining several rule
	// translations with ∧) parenthesize when Prec is below the slot minimum.
	Prec int `json:"prec"`
	// Regexes lists the literal regex patterns occurring in the expression
	// (each already vetted by RegexAccepted); codegen emits a compile-time
	// `#guard` checking `Cel.Regex.accepts` per pattern so the Lean build fails if
	// the runtime engine would not accept it.
	Regexes []string `json:"regexes,omitempty"`
	// Warnings notes semantic caveats of the translation (presence semantics
	// of has(), unresolved free identifiers, ...).
	Warnings []string `json:"warnings,omitempty"`
}

// Translate converts a CEL expression to a Lean proposition.
func Translate(cel string, opts Options) (*Result, error) {
	root, err := parseCEL(cel)
	if err != nil {
		return nil, err
	}
	return newTranslator(root, opts, "").translate(root, cel)
}

// Substitutions can be entire Lean expressions, such as a match over an
// optional field. Reserve every identifier they mention for both comprehension
// binders and guard hypotheses. CEL identifiers use only ASCII letters, digits
// and underscores, so this conservative tokenization also covers «quoted» names.
func reserveNames(names map[string]bool, expression string) {
	for _, name := range strings.FieldsFunc(expression, func(r rune) bool {
		return !(r == '_' || 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' || '0' <= r && r <= '9')
	}) {
		names[name] = true
	}
}

func newTranslator(root ast.Expr, opts Options, evaluationTimestamp string) *translator {
	used := map[string]bool{}
	collectIdents(root, used)

	varName := opts.Var
	if varName == "" {
		varName = "x"
	}
	if !opts.FixedVar && !strings.Contains(varName, ".") {
		// Renameable binder: dodge every identifier in the expression.
		varName = freshName(varName, used)
	}
	ambient := map[string]bool{
		"this": true, "rules": true, "request": true, "principal": true, "_": true,
		// These occur in generated Lean even when absent from substitutions.
		"Cel": true, "Std": true, "Int": true, "Array": true, "Int64": true, "UInt64": true, "Float": true, "ByteArray": true,
		"decide": true, "True": true, "False": true, "some": true, "none": true,
	}
	reserveNames(ambient, varName)
	reserveNames(ambient, evaluationTimestamp)
	for _, fields := range []map[string]ThisField{opts.ThisFields, opts.PathFields} {
		for _, field := range fields {
			reserveNames(ambient, field.Text)
			reserveNames(ambient, field.Has)
		}
	}
	for _, view := range opts.FieldViews {
		reserveNames(ambient, view.Default)
		reserveNames(ambient, view.ImplicitPresence)
	}
	for name := range ambient {
		used[name] = true
	}
	analysis := analyzePaths(root)
	pathTypes := descriptorTypes(opts.PathAttrs, opts.MessageTypes, analysis.paths)
	for path, view := range opts.FieldViews {
		if typ := pathTypes[path]; typ != nil {
			typ.view = &view
		}
	}
	return &translator{
		varName:             varName,
		evaluationTimestamp: evaluationTimestamp,
		ambient:             ambient,
		thisFields:          opts.ThisFields,
		pathFields:          opts.PathFields,
		pathTypes:           pathTypes,
		origins:             analysis.byID,
		used:                used,
		bound:               map[string][]binding{},
		warned:              map[string]bool{},
		regexes:             map[string]bool{},
	}
}

func (t *translator) translate(root ast.Expr, cel string) (*Result, error) {
	p, err := t.expr(root)
	if err != nil {
		return nil, err
	}
	if len(p.guards) > 0 {
		if p.kind == kTerm {
			return nil, errors.New("expression with indexing/arithmetic guards must be boolean-valued")
		}
		// Remaining guards close at the root: a CEL evaluation error anywhere
		// they cover makes the whole rule unsatisfied.
		p = t.closeGuards(p)
	}
	sort.Strings(t.warnings)
	regexes := make([]string, 0, len(t.regexes))
	for re := range t.regexes {
		regexes = append(regexes, re)
	}
	sort.Strings(regexes)
	source, depth, err := sourceExpr(root)
	if err != nil {
		return nil, err
	}
	return &Result{Lean: p.text, Var: t.varName, Kind: p.kind.String(), Prec: p.prec, Regexes: regexes, Warnings: t.warnings,
		Source: &SourceDescription{Original: cel, Expr: source, Depth: depth}}, nil
}

// freshName returns base if unused, else the first unused base_1, base_2, ...
func freshName(base string, used map[string]bool) string {
	name := base
	for i := 1; used[name]; i++ {
		name = fmt.Sprintf("%s_%d", base, i)
	}
	return name
}

func parseCEL(src string) (ast.Expr, error) {
	// No macro option: has/all/exists/exists_one/map/filter stay ordinary
	// calls instead of being expanded into fold comprehensions.
	p, err := parser.NewParser()
	if err != nil {
		return nil, err
	}
	parsed, iss := p.Parse(common.NewTextSource(src))
	if iss != nil && len(iss.GetErrors()) > 0 {
		return nil, errors.New(iss.ToDisplayString())
	}
	return parsed.Expr(), nil
}

func collectIdents(e ast.Expr, out map[string]bool) {
	switch e.Kind() {
	case ast.IdentKind:
		out[e.AsIdent()] = true
	case ast.SelectKind:
		collectIdents(e.AsSelect().Operand(), out)
	case ast.CallKind:
		c := e.AsCall()
		if c.IsMemberFunction() {
			collectIdents(c.Target(), out)
		}
		for _, a := range c.Args() {
			collectIdents(a, out)
		}
	case ast.ListKind:
		for _, el := range e.AsList().Elements() {
			collectIdents(el, out)
		}
	case ast.MapKind:
		for _, entry := range e.AsMap().Entries() {
			me := entry.AsMapEntry()
			collectIdents(me.Key(), out)
			collectIdents(me.Value(), out)
		}
	case ast.StructKind:
		for _, f := range e.AsStruct().Fields() {
			collectIdents(f.AsStructField().Value(), out)
		}
	case ast.ComprehensionKind:
		co := e.AsComprehension()
		collectIdents(co.IterRange(), out)
		collectIdents(co.AccuInit(), out)
		collectIdents(co.LoopCondition(), out)
		collectIdents(co.LoopStep(), out)
		collectIdents(co.Result(), out)
	}
}

type translator struct {
	varName             string
	evaluationTimestamp string               // available only for certificates with an explicit clock observation
	ambient             map[string]bool      // identifiers in the surrounding Lean context
	thisFields          map[string]ThisField // non-nil: message/struct-field mode
	pathFields          map[string]ThisField // exact deeper-path CEL value/presence views
	pathTypes           map[string]*valueType
	origins             map[int64]valueType
	// Certify reuses the types inferred during translation, including those
	// of computed receivers which have no descriptor path.
	exprTypes map[int64]valueType
	// Null tests can discard values. Check their entire subtree before
	// a parent can hide an unresolved operand behind a known result type.
	comparingNull bool
	used          map[string]bool // ambient, source and freshly allocated identifiers
	// A stack per comprehension variable handles shadowing.
	bound    map[string][]binding
	warnings []string
	warned   map[string]bool
	regexes  map[string]bool // literal regex patterns (for #guard emission)
}

func (t *translator) warn(msg string) {
	if !t.warned[msg] {
		t.warned[msg] = true
		t.warnings = append(t.warnings, msg)
	}
}

// newGuard allocates an error-guard with a fresh hypothesis name.
func (t *translator) newGuard(cond string) guard {
	hyp := freshName("h", t.used)
	t.used[hyp] = true
	return guard{hyp: hyp, cond: cond}
}

// closeGuards discharges a fragment's pending guards as nested dependent
// if-then-else: `(if h : g₁ then … P … else False)`. The guarded proposition
// is False whenever CEL evaluation of the covered subterms would error
// (out-of-range index, missing map key, arithmetic overflow) — matching
// CEL's error ⇒ rule-not-satisfied — and equals P exactly otherwise. The
// hypotheses stay in scope for the guarded text (getElem proofs).
func (t *translator) closeGuards(p piece) piece {
	if len(p.guards) == 0 {
		return p
	}
	f := t.falseBranch(p)
	close := func(branch piece) piece {
		text := t.liftProp(branch).text
		for i := len(branch.guards) - 1; i >= 0; i-- {
			g := branch.guards[i]
			text = g.wrap(text, "False")
		}
		return piece{text: "(" + text + ")", prec: precAtom, kind: kProp}
	}
	out, falsehood := close(p), close(f)
	out.falsehood = &falsehood
	return out
}

// falseBranch retains definedness: false and error are distinct outcomes.
func (t *translator) falseBranch(p piece) piece {
	if p.falsehood != nil {
		out := *p.falsehood
		out.guards = append(append([]guard{}, p.guards...), out.guards...)
		return out
	}
	p = t.liftProp(p)
	return piece{text: "¬" + p.at(precNot), prec: precNot, kind: kProp, guards: p.guards}
}

func (t *translator) booleanNot(p piece) piece {
	if len(p.guards) == 0 && p.falsehood == nil {
		return t.falseBranch(p)
	}
	p = t.closeGuards(p)
	out := t.falseBranch(p)
	p.falsehood = nil
	out.falsehood = &p
	return out
}

func mergeGuards(ps ...piece) []guard {
	var out []guard
	for _, p := range ps {
		out = append(out, p.guards...)
	}
	return out
}

// liftProp adapts a fragment for a position that requires a Prop. Lean's
// implicit coercion suffices for most Bools. Render literals as True/False
// and make the coercion explicit inside dependent guards.
func (t *translator) liftProp(p piece) piece {
	if p.kind == kBool && p.boolLit != nil {
		if *p.boolLit {
			return atom("True", kProp)
		}
		return atom("False", kProp)
	}
	// A dependent lookup must yield the same Prop in a structure field,
	// a subtype and its decision procedure. With an implicit coercion Lean
	// can instead infer a Bool-valued if and coerce the entire conditional.
	if p.kind == kBool && len(p.guards) > 0 && p.guards[len(p.guards)-1].dependent {
		p.text, p.prec = p.at(precCmp+1)+" = true", precCmp
	}
	p.kind = kProp
	return p
}

// boolify materializes Boolean values for strict contexts such as collection
// elements, countP and filter. A fallible predicate must produce either true
// or false before decide can safely turn its truth condition into a Bool.
// Non-Boolean values pass through unchanged.
func (t *translator) boolify(p piece) piece {
	if p.falsehood != nil {
		p = t.closeGuards(p)
		defined := t.binary(opOr, p, t.falseBranch(p))
		p.guards = []guard{t.newGuard(defined.at(precAnd + 1))}
		p.falsehood = nil
	}
	if p.kind == kProp {
		p.text, p.prec, p.kind = "decide "+p.at(precApp+1), precApp, kBool
		p.scalar = PathBool
	}
	return p
}

func (t *translator) expr(e ast.Expr) (piece, error) {
	return t.exprIn(e, valueOperand)
}

type exprUse int

const (
	valueOperand   exprUse = iota
	selectReceiver         // a sparse descriptor may only type the selected field
	nullOperand            // also permits a conditional with a literal null arm
)

func (t *translator) exprIn(e ast.Expr, use exprUse) (piece, error) {
	p, err := t.render(e, use)
	if err != nil {
		return piece{}, err
	}
	if p.kind == kBool || p.kind == kProp {
		p.scalar = PathBool
	}
	if t.comparingNull && use == valueOperand && !p.resolved() && numericFamily(p) == "" {
		return piece{}, errors.New("unsupported: unresolved operand type in a null comparison")
	}
	if t.exprTypes != nil {
		t.exprTypes[e.ID()] = p.valueType
	}
	return p, nil
}

func (t *translator) render(e ast.Expr, use exprUse) (piece, error) {
	switch e.Kind() {
	case ast.LiteralKind:
		return t.literal(e)
	case ast.IdentKind:
		return t.ident(e.AsIdent())
	case ast.SelectKind:
		return t.selectExpr(e.AsSelect(), false)
	case ast.CallKind:
		return t.call(e.AsCall(), use)
	case ast.ListKind:
		return t.list(e.AsList())
	case ast.MapKind:
		return t.mapLit(e.AsMap())
	case ast.StructKind:
		return piece{}, fmt.Errorf("unsupported: message literal %s{...}", e.AsStruct().TypeName())
	case ast.ComprehensionKind:
		return piece{}, errors.New("unsupported: bare comprehension expression")
	default:
		return piece{}, fmt.Errorf("unsupported CEL expression kind %v", e.Kind())
	}
}

func (t *translator) literal(e ast.Expr) (piece, error) {
	switch v := e.AsLiteral().(type) {
	case types.Bool:
		b := bool(v)
		return piece{text: strconv.FormatBool(b), prec: precAtom, kind: kBool, boolLit: &b}, nil
	case types.Int:
		p := atom(strconv.FormatInt(int64(v), 10), kTerm)
		if int64(v) < 0 {
			p.prec = precNeg // "-1" needs parens in argument position
		}
		p.num = &constNum{kind: constInt, i: int64(v)}
		return p, nil
	case types.Uint:
		p := atom(strconv.FormatUint(uint64(v), 10), kTerm)
		p.num = &constNum{kind: constUint, u: uint64(v)}
		return p, nil
	case types.Double:
		p := atom(leanFloat(float64(v)), kTerm)
		p.num = &constNum{kind: constDouble, d: float64(v)}
		return p, nil
	case types.String:
		p := atom(leanString(string(v)), kTerm)
		p.scalar = PathString
		p.noArithErr = true // string concat cannot error
		return p, nil
	case types.Bytes:
		p := leanBytes([]byte(v))
		p.scalar = PathBytes
		p.noArithErr = true
		return p, nil
	case types.Null:
		return atom("none", kTerm).typed(valueType{scalar: pathNull}), nil
	default:
		return piece{}, fmt.Errorf("unsupported literal %v", e.AsLiteral())
	}
}

func (t *translator) ident(name string) (piece, error) {
	switch {
	case len(t.bound[name]) > 0:
		// A comprehension binder shadows any outer identifier, including
		// `this` and `now`, and carries the element's descriptor typing.
		b := t.bound[name][len(t.bound[name])-1]
		return t.element(atom(leanIdent(b.lean), kTerm), b.typ, b.direct), nil
	case name == "this":
		if t.thisFields != nil {
			return piece{}, errors.New("in message-field mode `this` may only appear as a field selection (this.field)")
		}
		var p piece
		if strings.Contains(t.varName, ".") {
			// Pre-rendered projection like "b.name": atomic, emitted verbatim.
			p = atom(t.varName, kTerm)
		} else {
			p = atom(leanIdent(t.varName), kTerm)
		}
		// Descriptor knowledge about `this` itself: the enum integer view and
		// the numeric domain driving literal range checks / arithmetic width.
		if root := t.pathTypes[""]; root != nil {
			p = p.typed(*root)
		}
		return p, nil
	case name == "now" || name == ".now":
		if t.evaluationTimestamp == "" {
			return piece{}, errors.New("unsupported CEL identifier `now`: validators require an explicit evaluation timestamp")
		}
		if name == ".now" {
			return piece{}, errors.New("the clock observation requires the unqualified CEL identifier `now`")
		}
		return atom(t.evaluationTimestamp, kTerm).typed(valueType{scalar: PathTimestamp}), nil
	default:
		t.warn(fmt.Sprintf("free identifier %q kept verbatim; it must resolve in the Lean context of the generated code", name))
		return atom(leanIdent(name), kTerm), nil
	}
}

// binding is a comprehension variable in scope.
type binding struct {
	lean   string
	typ    valueType
	direct bool
}

func (t *translator) isThisField(sel ast.SelectExpr) bool {
	return t.thisFields != nil && len(t.bound["this"]) == 0 &&
		sel.Operand().Kind() == ast.IdentKind && sel.Operand().AsIdent() == "this"
}

func (t *translator) pathOf(e ast.Expr) (string, bool) {
	return t.origins[e.ID()].directPath()
}

// selectExpr renders a field selection. deeper marks selections whose result
// is immediately selected again: in CEL every non-final hop of a path is
// message-typed, and the base codegen represents message fields as Option
// with a generated value-or-default getter (`subD`), so intermediate hops
// select the getter — giving chains CEL's default-instance traversal
// semantics (`this.a.b.c` → `x.aD.bD.c`).
func (t *translator) selectExpr(sel ast.SelectExpr, deeper bool) (piece, error) {
	source := t.origins[sel.Operand().ID()].field(sel.FieldName())
	ownPath, direct := source.directPath()
	typ := t.originType(source)

	if mapped, ok := t.pathFields[ownPath]; direct && ok {
		if mapped.Text == "" {
			return piece{}, fmt.Errorf("path this.%s has no direct Lean value view", ownPath)
		}
		return atom(mapped.Text, kTerm).typed(typ), nil
	}

	var p piece
	if t.isThisField(sel) {
		// Head of a message-rule path: the mapped text is already the field's
		// base-typed CEL value, so no getter applies regardless of depth.
		mapped, ok := t.thisFields[sel.FieldName()]
		if !ok {
			return piece{}, fmt.Errorf("message rule references unknown field %q", sel.FieldName())
		}
		if mapped.Text == "" {
			return piece{}, fmt.Errorf("message rule accesses the value of field %q, which has no direct Lean counterpart (oneof member); only has(this.%s) is supported", sel.FieldName(), sel.FieldName())
		}
		p = atom(mapped.Text, kTerm)
	} else {
		op, err := t.selectOperand(sel)
		if err != nil {
			return piece{}, err
		}
		// A computed map has no descriptor path. Select its value in the
		// same way as explicit indexing, including the missing-key guard.
		if op.key != nil {
			return t.guardedIndex(op, atom(leanString(sel.FieldName()), kTerm), source.direct), nil
		}
		p = piece{text: typ.fieldGetter(op.at(precApp+1), sel.FieldName(), deeper), prec: precAtom, kind: kTerm, guards: op.guards}
	}
	p = t.element(p, typ, direct)
	if sel.IsTestOnly() {
		// Unreachable with macros disabled, but translate faithfully.
		return t.presence(p), nil
	}
	return p, nil
}

// selectOperand translates the operand of a field selection (recursing with
// the intermediate-hop getter convention when it is itself a selection).
func (t *translator) selectOperand(sel ast.SelectExpr) (piece, error) {
	var p piece
	var err error
	switch sel.Operand().Kind() {
	case ast.SelectKind:
		p, err = t.selectExpr(sel.Operand().AsSelect(), true)
		if t.exprTypes != nil {
			t.exprTypes[sel.Operand().ID()] = p.valueType
		}
	case ast.IdentKind:
		p, err = t.exprIn(sel.Operand(), selectReceiver)
	default:
		p, err = t.expr(sel.Operand())
	}
	if err != nil {
		return piece{}, err
	}
	// Check the receiver before a field read or has() can hide it. Sparse
	// descriptors may type only the selected field of a message.
	if p.key != nil {
		if p.key.scalar != PathString {
			return piece{}, errors.New("CEL field selection requires a string map key")
		}
	} else if p.scalar != PathMessage && p.scalar != PathMessageField {
		if typ := cmp.Or(numericFamily(p), p.carrier()); typ != "" {
			return piece{}, fmt.Errorf("CEL field selection requires a message or string-keyed map, got %s", typ)
		}
	}
	return p, nil
}

// Field reads use the checked descriptor types of all possible receivers.
// No path substitution is safe for a computed receiver: keep the actual
// expression (including any guards) and project its stored field.
func (t *translator) originType(o valueType) valueType {
	var typ valueType
	for _, path := range o.paths {
		if v := t.pathTypes[path]; v != nil {
			typ = mergeTypes(typ, *v)
		}
	}
	return typ
}

func (typ valueType) fieldGetter(receiver, name string, deeper bool) string {
	if typ.view != nil {
		return typ.view.value(receiver, name)
	}
	// Without a descriptor view, use the structure defaults. The protobuf
	// generator supplies a view above to override opaque enum defaults.
	if typ.scalar == PathMessageField {
		return "(" + receiver + "." + ProtoFieldIdent(name) + ".getD {})"
	}
	if (deeper && typ.key == nil) || typ.isMessage() {
		return receiver + "." + leanIdent(protoFieldName(name)+"D")
	}
	return receiver + "." + ProtoFieldIdent(name)
}

// guardedIndex renders indexing with CEL's error semantics: the element via
// `getElem?`/`Option.get` under a pending isSome guard, so an out-of-range
// index or missing key falsifies the enclosing guarded proposition.
func (t *translator) guardedIndex(recv, idx piece, direct bool) piece {
	if recv.key != nil && recv.key.dom != nil && idx.dom != nil && idx.dom.float {
		opt := "(Cel.lookupDouble" + recv.key.dom.lean + "? " + recv.at(precApp+1) + " " + idx.at(precApp+1) + ")"
		p := t.requireSome(opt, mergeGuards(recv, idx), recv.indexed().elem != nil || recv.prec < precApp)
		return t.element(p, recv.indexed(), direct)
	}
	// Change signedness only inside the successful conversion branch. The
	// narrower protobuf lookup then independently checks its storage width.
	key := idx
	check := ""
	if recv.key != nil && recv.key.dom != nil && idx.dom != nil && recv.key.dom.unsigned != idx.dom.unsigned {
		conversion := "Cel.toInt"
		if recv.key.dom.unsigned {
			conversion = "Cel.toUInt"
		}
		check = conversion + "Ok " + idx.at(precApp+1)
		key.text, key.prec = conversion+" "+idx.at(precApp+1), precApp
	}
	optText := "(" + recv.at(precApp+1) + "[" + key.text + "]?)"
	// Only a known sequence needs conversion to a Nat position. An indexed
	// path alone could name a map value, so preserve its key for GetElem?.
	if family := numericFamily(idx); recv.isSequence() && (family == "UInt64" || family == "Float") {
		optText = "(Cel.Numeric.lookup? " + recv.at(precApp+1) + " " + t.exactNumeric(idx, family) + ")"
	}
	if recv.key != nil && (recv.key.dom == domI32 || recv.key.dom == domU32) {
		optText = "(Cel.lookup" + recv.key.dom.lean + "? " + recv.at(precApp+1) + " " + key.at(precApp+1) + ")"
	}
	if check != "" {
		optText = "(if " + check + " then " + optText + " else none)"
	}
	p := t.requireSome(optText, mergeGuards(recv, idx), recv.indexed().elem != nil || recv.prec < precApp)
	return t.element(p, recv.indexed(), direct)
}

// Repeating a computed collection in the guard and the dependent get can
// exhaust Lean's elaborator. Bind such intermediate results once.
func (t *translator) requireSome(optText string, guards []guard, share bool) piece {
	prefix := ""
	if share {
		name := freshName("lookup", t.used)
		t.used[name] = true
		prefix = "let " + name + " := " + optText + "; "
		optText = name
	}
	g := t.newGuard(optText + ".isSome")
	g.prefix, g.dependent = prefix, true
	return piece{text: optText + ".get " + g.hyp, prec: precApp, kind: kTerm, guards: append(guards, g)}
}

func (t *translator) presence(fieldSel piece) piece {
	t.warn("has(...) maps to Option.isSome: valid for explicit-presence fields (optional/message/oneof member); " +
		"CEL defines different presence semantics for repeated/map/implicit-presence fields")
	return piece{text: fieldSel.at(precApp+1) + ".isSome", prec: precAtom, kind: kBool, guards: fieldSel.guards}
}

// At a homogeneous collection boundary settle each value's type before Lean
// can infer it from its siblings, including nested arrays of protobuf scalars.
func (t *translator) collectionValue(p piece) piece {
	return t.normalize(t.numericValue(t.boolify(p)))
}

// Collection literals retain their CEL types even when a protobuf field is
// on the other side. In particular, Lean must never infer UInt32 for a CEL
// uint literal just because the expression compares it with a repeated field.
func (t *translator) list(l ast.ListExpr) (piece, error) {
	// Emit Array literals: grpc-lean maps repeated fields to Array, so
	// list-typed comparisons and memberships line up.
	parts := make([]string, 0, len(l.Elements()))
	var guards []guard
	var nums []*constNum
	elem := valueType{open: true}
	for _, el := range l.Elements() {
		p, err := t.expr(el)
		if err != nil {
			return piece{}, err
		}
		p = t.collectionValue(p)
		if err := checkCarriers("list", elem, p.valueType); err != nil {
			return piece{}, err
		}
		elem = mergeTypes(elem, p.valueType)
		parts = append(parts, p.text)
		guards = append(guards, p.guards...)
		if p.num != nil {
			nums = append(nums, p.num)
		}
	}
	out := atom("#["+strings.Join(parts, ", ")+"]", kTerm)
	out.guards = guards
	out.nums = nums
	out.valueType = arrayOf(elem)
	out.noArithErr = true // list concatenation cannot error
	return out, nil
}

// Check each key before combining entries or reducing a null comparison.
func checkMapKey(key valueType) error {
	if key.scalar == PathBool || key.scalar == PathString || key.dom != nil && !key.dom.float {
		return nil
	}
	return fmt.Errorf("CEL map key must be bool, int, uint, or string, got %s", cmp.Or(key.carrier(), "unknown"))
}

func (t *translator) mapLit(m ast.MapExpr) (piece, error) {
	parts := make([]string, 0, len(m.Entries()))
	var guards []guard
	var keyNums []*constNum
	key, value := valueType{open: true}, valueType{open: true}
	for _, entry := range m.Entries() {
		me := entry.AsMapEntry()
		k, err := t.expr(me.Key())
		if err != nil {
			return piece{}, err
		}
		v, err := t.expr(me.Value())
		if err != nil {
			return piece{}, err
		}
		k, v = t.collectionValue(k), t.collectionValue(v)
		if err := checkMapKey(k.valueType); err != nil {
			return piece{}, err
		}
		if err := checkCarriers("map key", key, k.valueType); err != nil {
			return piece{}, err
		}
		if err := checkCarriers("map value", value, v.valueType); err != nil {
			return piece{}, err
		}
		key, value = mergeTypes(key, k.valueType), mergeTypes(value, v.valueType)
		parts = append(parts, "("+k.text+", "+v.text+")")
		guards = append(guards, k.guards...)
		guards = append(guards, v.guards...)
		if k.num != nil {
			// `e in {…}` tests key membership, so the keys are what a typed
			// left operand's domain must accept.
			keyNums = append(keyNums, k.num)
		}
	}
	return piece{
		text:       "Std.HashMap.ofList [" + strings.Join(parts, ", ") + "]",
		prec:       precApp,
		kind:       kTerm,
		guards:     guards,
		nums:       keyNums,
		valueType:  mapOf(key, value),
		noArithErr: true,
	}, nil
}

// binOp describes a Lean infix operator.
type binOp struct {
	symbol   string
	prec     int
	leftMin  int
	rightMin int
	operand  func(*translator, piece) piece // lifting applied to operands
	result   kind
}

var (
	opAnd = binOp{"∧", precAnd, precAnd + 1, precAnd, (*translator).liftProp, kProp}
	opOr  = binOp{"∨", precOr, precOr + 1, precOr, (*translator).liftProp, kProp}
)

func cmpOp(symbol string) binOp {
	return binOp{symbol, precCmp, precCmp + 1, precCmp + 1, nil, kProp}
}

func arithOp(symbol string) binOp {
	// infixl: right operand needs the next level.
	prec := precMul
	if symbol == "+" || symbol == "-" {
		prec = precAdd
	}
	return binOp{symbol, prec, prec, prec + 1, nil, kTerm}
}

func (t *translator) binary(op binOp, l, r piece) piece {
	if op.operand != nil {
		l, r = op.operand(t, l), op.operand(t, r)
	}
	return piece{
		text:   l.at(op.leftMin) + " " + op.symbol + " " + r.at(op.rightMin),
		prec:   op.prec,
		kind:   op.result,
		guards: mergeGuards(l, r),
	}
}

// flatten collects the operand spine of a left-associated &&/|| chain so it
// can be emitted as the natural n-ary `a ∧ b ∧ c` (Lean's ∧/∨ are right
// associative; conjunction is associative so re-association is sound).
func flatten(fn string, e ast.Expr, out *[]ast.Expr) {
	if e.Kind() == ast.CallKind {
		c := e.AsCall()
		if c.FunctionName() == fn && !c.IsMemberFunction() && len(c.Args()) == 2 {
			flatten(fn, c.Args()[0], out)
			flatten(fn, c.Args()[1], out)
			return
		}
	}
	*out = append(*out, e)
}

func (t *translator) logicalChain(fn string, op binOp, c ast.CallExpr) (piece, error) {
	var operands []ast.Expr
	flatten(fn, c.Args()[0], &operands)
	flatten(fn, c.Args()[1], &operands)
	parts := make([]string, 0, len(operands))
	falseParts := make([]string, 0, len(operands))
	fallible := false
	dual := opOr
	if fn == operators.LogicalOr {
		dual = opAnd
	}
	for _, o := range operands {
		p, err := t.expr(o)
		if err != nil {
			return piece{}, err
		}
		if t.comparingNull && p.scalar != PathBool {
			return piece{}, fmt.Errorf("CEL %s requires Bool operands", op.symbol)
		}
		p = t.closeGuards(p)
		fallible = fallible || p.falsehood != nil
		falseParts = append(falseParts, t.falseBranch(p).at(dual.leftMin))
		// leftMin is the stricter side; using it for every operand of the
		// chain is safe for an associative operator.
		parts = append(parts, t.liftProp(p).at(op.leftMin))
	}
	out := piece{text: strings.Join(parts, " "+op.symbol+" "), prec: op.prec, kind: kProp}
	if fallible {
		out.falsehood = &piece{text: strings.Join(falseParts, " "+dual.symbol+" "), prec: dual.prec, kind: kProp}
	}
	return out, nil
}

func (t *translator) call(c ast.CallExpr, use exprUse) (piece, error) {
	fn := c.FunctionName()
	args := c.Args()

	switch fn {
	case "dyn":
		if c.IsMemberFunction() || len(args) != 1 {
			return piece{}, errors.New("dyn() requires one argument")
		}
		return t.exprIn(args[0], use)
	case operators.LogicalAnd:
		return t.logicalChain(fn, opAnd, c)
	case operators.LogicalOr:
		return t.logicalChain(fn, opOr, c)
	case operators.LogicalNot:
		p, err := t.expr(args[0])
		if err != nil {
			return piece{}, err
		}
		if p.scalar != PathBool {
			return piece{}, errors.New("CEL logical not requires a Bool operand")
		}
		return t.booleanNot(p), nil
	case operators.Negate:
		return t.negate(args[0])
	case operators.Equals, operators.NotEquals:
		return t.equality(fn, args)
	case operators.Less:
		return t.binaryArgs(cmpOp("<"), args)
	case operators.LessEquals:
		return t.binaryArgs(cmpOp("≤"), args)
	case operators.Greater:
		return t.binaryArgs(cmpOp(">"), args)
	case operators.GreaterEquals:
		return t.binaryArgs(cmpOp("≥"), args)
	case operators.In, operators.OldIn:
		return t.membership(args)
	case operators.Add:
		return t.arith(arithOp("+"), "addOk", args)
	case operators.Subtract:
		return t.arith(arithOp("-"), "subOk", args)
	case operators.Multiply:
		return t.arith(arithOp("*"), "mulOk", args)
	case operators.Divide:
		return t.arith(arithOp("/"), "divOk", args)
	case operators.Modulo:
		return t.arith(arithOp("%"), "modOk", args)
	case operators.Index:
		return t.index(args)
	case operators.Conditional:
		return t.conditional(args, use)
	case operators.OptIndex, operators.OptSelect:
		return piece{}, fmt.Errorf("unsupported: CEL optional syntax (%s)", fn)
	}

	return t.function(c)
}

// Check arithmetic and ordering before a null comparison can discard the
// operation. A numeral (even under dyn) has a CEL family before it has a
// Lean carrier. Keep its rendering unchanged for field-width range checks.
// Time arithmetic is resolved separately by timeResult.
func (t *translator) checkBinaryOverload(op binOp, l, r piece) error {
	lf, rf := numericFamily(l), numericFamily(r)
	left, right := cmp.Or(lf, l.carrier()), cmp.Or(rf, r.carrier())
	unknown := left == "" || right == ""
	if left == "" && right == "" {
		return nil
	}
	ordered := op.result == kProp
	if lf != "" && rf != "" && lf != rf {
		if ordered {
			return nil
		}
		return fmt.Errorf("CEL %s requires matching numeric types, got %s and %s", op.symbol, lf, rf)
	}
	if left == right || unknown {
		if n := cmp.Or(lf, rf); n != "" && (op.symbol != "%" || n != "Float") {
			return nil
		}
		switch cmp.Or(l.scalar, r.scalar) {
		case PathString, PathBytes:
			if ordered || op.symbol == "+" {
				return nil
			}
		case PathBool:
			if ordered {
				return nil
			}
		case PathTimestamp, PathDuration:
			if ordered || unknown && (op.symbol == "+" || op.symbol == "-") {
				return nil
			}
		}
		if op.symbol == "+" && (l.elem != nil || r.elem != nil) && l.key == nil && r.key == nil {
			return nil
		}
	}
	return fmt.Errorf("no matching overload for CEL %s with %s and %s", op.symbol, cmp.Or(left, "unknown"), cmp.Or(right, "unknown"))
}

func (t *translator) binaryArgs(op binOp, args []ast.Expr) (piece, error) {
	l, err := t.expr(args[0])
	if err != nil {
		return piece{}, err
	}
	r, err := t.expr(args[1])
	if err != nil {
		return piece{}, err
	}
	if err := t.checkBinaryOverload(op, l, r); err != nil {
		return piece{}, err
	}
	// Ordering is strict, even when the result is only tested for null.
	// Lean orders Bool values, not their truth propositions.
	l, r = t.boolify(l), t.boolify(r)
	// Descriptor-aware checks: a literal outside the typed operand's domain
	// would silently wrap at elaboration, two proto integers of different
	// widths only unify once the narrower one is lifted to CEL's width, and a
	// `float` field is compared at the double precision CEL uses.
	l, r = t.widenFloat(l), t.widenFloat(r)
	if err := t.checkLiterals(l, r); err != nil {
		return piece{}, err
	}
	if operation, ok := map[string]string{"<": "less", "≤": "lessEqual", ">": "greater", "≥": "greaterEqual"}[op.symbol]; ok {
		if out, mixed := t.mixedComparison(operation, l, r); mixed {
			return out, nil
		}
	}
	l, r = t.unifyWidth(l, r)
	out := t.binary(op, l, r)
	// CEL ordered double comparison errors on NaN. The definedness rail
	// must survive negation and enclosing Boolean operators.
	if (op.symbol == "<" || op.symbol == "≤" || op.symbol == ">" || op.symbol == "≥") &&
		((l.dom != nil && l.dom.float) || (r.dom != nil && r.dom.float) ||
			(l.num != nil && l.num.kind == constDouble) || (r.num != nil && r.num.kind == constDouble)) {
		out.guards = append(out.guards, t.newGuard("Cel.floatOrderOk "+l.at(precApp+1)+" "+r.at(precApp+1)))
	}
	return out, nil
}

func (t *translator) membership(args []ast.Expr) (piece, error) {
	item, err := t.expr(args[0])
	if err != nil {
		return piece{}, err
	}
	collection, err := t.expr(args[1])
	if err != nil {
		return piece{}, err
	}
	if t.comparingNull && collection.elem == nil {
		return piece{}, errors.New("CEL membership requires a list or map")
	}
	item = t.boolify(item)
	right := atom("b", kTerm).typed(collection.iterated())
	if collection.key != nil {
		// Compare at CEL width so a protobuf int32 accepts an int literal.
		// An untyped standalone path takes its type from the map.
		key, lookup := t.widen(right).valueType, t.numericValue(item).valueType
		if lookup.carrier() == "" {
			lookup = key
		}
		if err := checkMapKey(lookup); err != nil {
			return piece{}, err
		}
		if err := checkCarriers("map key", key, lookup); err != nil {
			return piece{}, err
		}
	}
	if err := t.checkLiterals(t.widenFloat(item), collection); err != nil {
		return piece{}, err
	}
	if right.dom != nil && (item.num != nil || item.sizeTerm) {
		item = t.numericValue(item)
	}
	left := atom("a", kTerm).typed(item.valueType)
	left, right = t.widenFloat(left), t.widenFloat(right)
	comparison := ""
	if mixed, ok := t.mixedComparison("equal", left, right); ok {
		comparison = mixed.text
	} else {
		var compare string
		if left.elem != nil || right.elem != nil {
			left, right, compare = t.comparableCollections(left, right)
		} else {
			left, right = t.unifyWidth(left, right)
		}
		if compare == "" {
			comparison = left.at(precApp+1) + " == " + right.at(precApp+1)
		} else {
			comparison = compare + " " + left.at(precApp+1) + " " + right.at(precApp+1)
		}
	}
	return piece{text: "Cel.containsBy (fun a b => " + comparison + ") " + item.at(precApp+1) +
		" (Cel.toList " + collection.at(precApp+1) + ")", prec: precApp, kind: kBool,
		guards: mergeGuards(item, collection)}, nil
}

// arith renders +/-/*/(/)/(%) with CEL's overflow-error semantics: constant
// operands fold and range-check in Go; otherwise (okFn non-empty) a
// Cel.addOk/subOk/mulOk guard is attached, so an evaluation that would
// overflow in CEL falsifies the guarded proposition. Operands that cannot
// produce arithmetic errors (string/bytes/list concatenation) skip the
// guard. Division and modulo also check zero divisors and
// signed overflow after widening to CEL's numeric domain.
//
// Widening: CEL performs *all* integer arithmetic at 64 bits, so a 32-bit
// proto field whose domain the plugin supplied is lifted to its CEL width
// first (`x.toInt64`). That makes both the result and the emitted guard
// CEL-exact, instead of the conservative 32-bit condition the untyped
// translation has to assume.
func (t *translator) arith(op binOp, okFn string, args []ast.Expr) (piece, error) {
	l, err := t.expr(args[0])
	if err != nil {
		return piece{}, err
	}
	r, err := t.expr(args[1])
	if err != nil {
		return piece{}, err
	}
	// Unlike collection concatenation, adding a duration to a timestamp
	// accepts two different carriers. Retain the result type at later joins.
	timeType := timeResult(op.symbol, l.scalar, r.scalar)
	if timeType == 0 {
		if err := t.checkBinaryOverload(op, l, r); err != nil {
			return piece{}, err
		}
		if op.symbol == "+" {
			l, r = t.normalize(l), t.normalize(r)
			if err := checkCarriers("addition", l.valueType, r.valueType); err != nil {
				return piece{}, err
			}
		}
	}
	l, r = t.widen(l), t.widen(r)
	// Without a field or another typed operand to anchor the numerals,
	// Lean defaults 1 - 2 to Nat subtraction, silently producing zero.
	if l.num != nil && r.num != nil {
		l, r = t.numericValue(l), t.numericValue(r)
	}
	if err := t.checkLiterals(l, r); err != nil {
		return piece{}, err
	}
	out := t.binary(op, l, r)
	out.dom = arithDom(l, r)
	if timeType != 0 {
		out.scalar = timeType
	} else if op.symbol == "+" {
		out.valueType = mergeTypes(l.valueType, r.valueType)
	}
	switch {
	case okFn == "divOk" || okFn == "modOk":
		g := t.newGuard("Cel." + okFn + " " + l.at(precApp+1) + " " + r.at(precApp+1))
		out.guards = append(out.guards, g)
	case l.num != nil && r.num != nil:
		// Reject constant overflow at generation time.
		num, err := foldConstArith(op.symbol, l.num, r.num)
		if err != nil {
			return piece{}, fmt.Errorf("%v in %q", err, l.text+" "+op.symbol+" "+r.text)
		}
		out.num = num
	case op.symbol == "+" && (l.noArithErr || r.noArithErr):
		out.noArithErr = true
	default:
		g := t.newGuard("Cel." + okFn + " " + l.at(precApp+1) + " " + r.at(precApp+1))
		out.guards = append(out.guards, g)
	}
	return out, nil
}

// foldConstArith evaluates constant integer/uint arithmetic in the CEL
// domain, rejecting overflow at generation time (CEL would error on every
// evaluation, so the rule could never be satisfied). Doubles never error.
func foldConstArith(symbol string, l, r *constNum) (*constNum, error) {
	switch l.kind {
	case constDouble:
		return &constNum{kind: constDouble}, nil
	case constInt:
		var v int64
		var ok bool
		switch symbol {
		case "+":
			v = l.i + r.i
			ok = (r.i >= 0) == (v >= l.i)
		case "-":
			v = l.i - r.i
			ok = (r.i >= 0) == (v <= l.i)
		case "*":
			v = l.i * r.i
			ok = l.i == 0 ||
				((l.i != -1 || r.i != math.MinInt64) && (r.i != -1 || l.i != math.MinInt64) && v/l.i == r.i)
		}
		if !ok {
			return nil, errors.New("constant arithmetic overflows int64 (CEL errors on every evaluation)")
		}
		return &constNum{kind: constInt, i: v}, nil
	case constUint:
		var v uint64
		var ok bool
		switch symbol {
		case "+":
			v = l.u + r.u
			ok = v >= l.u
		case "-":
			v = l.u - r.u
			ok = r.u <= l.u
		case "*":
			v = l.u * r.u
			ok = l.u == 0 || v/l.u == r.u
		}
		if !ok {
			return nil, errors.New("constant arithmetic overflows uint64 (CEL errors on every evaluation)")
		}
		return &constNum{kind: constUint, u: v}, nil
	}
	return nil, nil
}

// negate renders CEL unary minus, checking constant overflow in Go and
// attaching a Cel.negOk guard to computed operands.
func (t *translator) negate(arg ast.Expr) (piece, error) {
	p, err := t.expr(arg)
	if err != nil {
		return piece{}, err
	}
	p = t.numericValue(p)
	if p.dom == nil || p.dom.unsigned {
		return piece{}, errors.New("CEL unary minus requires a signed integer or floating-point operand")
	}
	// Adjacent minus signs would start a Lean line comment.
	out := piece{text: "-" + p.at(precNeg+1), prec: precNeg, kind: kTerm, guards: p.guards, valueType: p.valueType}
	switch {
	case p.num != nil:
		switch p.num.kind {
		case constInt:
			if p.num.i == math.MinInt64 {
				return piece{}, errors.New("constant negation overflows int64 (CEL errors on every evaluation)")
			}
			out.num = &constNum{kind: constInt, i: -p.num.i}
		case constDouble:
			out.num = &constNum{kind: constDouble}
		}
	default:
		g := t.newGuard("Cel.negOk " + p.at(precApp+1))
		out.guards = append(out.guards, g)
	}
	return out, nil
}

// dyn changes CEL type checking, never the value or its nullability.
func unwrapDyn(e ast.Expr) ast.Expr {
	inner, _ := unwrapDynDepth(e)
	return inner
}

func unwrapDynDepth(e ast.Expr) (ast.Expr, int) {
	depth := 0
	for e.Kind() == ast.CallKind {
		c := e.AsCall()
		if c.FunctionName() != "dyn" || c.IsMemberFunction() || len(c.Args()) != 1 {
			break
		}
		e = c.Args()[0]
		depth++
	}
	return e, depth
}

func isNull(e ast.Expr) bool {
	e = unwrapDyn(e)
	if e.Kind() != ast.LiteralKind {
		return false
	}
	_, ok := e.AsLiteral().(types.Null)
	return ok
}

// Translate the complete operand, including dyn and both conditional arms,
// in the current descriptor and binder scope. Only then may a null test
// discard the value. It must never discard the conditions for producing it.
func (t *translator) compareNull(e ast.Expr, unequal bool) (piece, error) {
	outer := t.comparingNull
	t.comparingNull = true
	defer func() { t.comparingNull = outer }()
	p, err := t.exprIn(e, nullOperand)
	if err != nil {
		return piece{}, err
	}
	// The standalone translator can leave an untyped path for Lean to
	// check only if this comparison itself cannot be folded away.
	if !p.resolved() && numericFamily(p) == "" {
		if _, direct := t.pathOf(e); outer || !direct || p.carrier() != "" {
			return piece{}, errors.New("unsupported: unresolved null comparison operand")
		}
		symbol := "="
		if unequal {
			symbol = "≠"
		}
		return t.binary(cmpOp(symbol), p, atom("none", kTerm)), nil
	}
	return t.nullTest(e, p, unequal)
}

// Nullable branches cannot share a single Lean value type. Keep their
// translated operands so only the selected branch has to be defined.
type nullableConditional struct {
	cond, yes, no piece
}

func (t *translator) nullTest(e ast.Expr, p piece, unequal bool) (piece, error) {
	e = unwrapDyn(e)
	p = t.boolify(p)
	switch {
	case p.nullable != nil:
		c, args := p.nullable, e.AsCall().Args()
		a, err := t.nullTest(args[1], c.yes, unequal)
		if err != nil {
			return piece{}, err
		}
		b, err := t.nullTest(args[2], c.no, unequal)
		if err != nil {
			return piece{}, err
		}
		return t.joinConditional(c.cond, a, b, valueType{scalar: PathBool})
	case p.scalar == PathOption:
		test := piece{text: p.at(precApp+1) + ".isSome", prec: precAtom, kind: kBool, guards: p.guards}
		if !unequal {
			return t.booleanNot(test), nil
		}
		return t.liftProp(test), nil
	default:
		// A merged message origin alone does not certify nullability.
		// Concrete CEL scalars and collections are non-null whenever
		// evaluation succeeds, including when wrapped in dyn().
		_, direct := t.pathOf(e)
		null := isNull(e)
		if (p.scalar == pathNull && !null) || (!direct && (p.scalar == PathMessage || p.scalar == PathMessageField)) {
			return piece{}, errors.New("unsupported: cannot determine the nullability of a computed value")
		}
		// Retain the strict operand's guards even for a constant result.
		// For predicates this also requires a successful true or false.
		text := "False"
		if unequal != null {
			text = "True"
		}
		return piece{text: text, prec: precAtom, kind: kProp, guards: p.guards}, nil
	}
}

// equality renders ==/!=. When an operand is itself a proposition (e.g. the
// CEL bool-of-bools `(a == b) == c`), propositional equality would not
// type-check against a Bool operand, so ↔ is used instead. Equality is
// error-strict: both operands must produce a value.
func (t *translator) equality(fn string, args []ast.Expr) (piece, error) {
	for index, arg := range args {
		if isNull(arg) {
			return t.compareNull(args[1-index], fn == operators.NotEquals)
		}
	}
	l, lerr := t.expr(args[0])
	r, rerr := t.expr(args[1])
	if lerr != nil {
		return piece{}, lerr
	}
	if rerr != nil {
		return piece{}, rerr
	}
	// Materialize fallible predicates before any specialized equality
	// overload can consume their truth condition without their falsehood.
	if l.falsehood != nil || r.falsehood != nil {
		l, r = t.boolify(l), t.boolify(r)
	}
	if l.elem != nil || r.elem != nil {
		var compare string
		l, r, compare = t.comparableCollections(l, r)
		if compare != "" {
			text := compare + " " + l.at(precApp+1) + " " + r.at(precApp+1)
			if fn == operators.NotEquals {
				text = "!(" + text + ")"
			}
			return piece{text: text, prec: precApp, kind: kBool, guards: mergeGuards(l, r)}, nil
		}
	}
	l, r = t.widenFloat(l), t.widenFloat(r)
	if err := t.checkLiterals(l, r); err != nil {
		return piece{}, err
	}
	if out, mixed := t.mixedComparison("equal", l, r); mixed {
		if fn == operators.NotEquals {
			out.text = "!(" + out.text + ")"
		}
		return out, nil
	}
	l, r = t.unifyWidth(l, r)
	// CEL compares temporal values by their nanoseconds. Protobuf unknown
	// fields are not part of the instant or duration being compared.
	if l.scalar == PathTimestamp || r.scalar == PathTimestamp || l.scalar == PathDuration || r.scalar == PathDuration {
		symbol := "=="
		if fn == operators.NotEquals {
			symbol = "!="
		}
		return piece{text: l.at(precCmp+1) + " " + symbol + " " + r.at(precCmp+1),
			prec: precCmp, kind: kBool, guards: mergeGuards(l, r)}, nil
	}
	// Propositional equality is reflexive, whereas IEEE equality rejects NaN.
	// Descriptor-known floats and floating literals select IEEE comparison.
	if (l.dom != nil && l.dom.float) || (r.dom != nil && r.dom.float) ||
		(l.num != nil && l.num.kind == constDouble) || (r.num != nil && r.num.kind == constDouble) {
		text := "Cel.floatEq " + l.at(precApp+1) + " " + r.at(precApp+1)
		if fn == operators.NotEquals {
			text = "!(" + text + ")"
		}
		return piece{text: text, prec: precApp, kind: kBool, guards: mergeGuards(l, r)}, nil
	}
	if l.kind == kProp || r.kind == kProp {
		guards := mergeGuards(l, r)
		l, r = t.liftProp(l), t.liftProp(r)
		iff := piece{text: l.at(precIff+1) + " ↔ " + r.at(precIff+1), prec: precIff, kind: kProp, guards: guards}
		if fn == operators.NotEquals {
			return piece{text: "¬(" + iff.text + ")", prec: precNot, kind: kProp, guards: guards}, nil
		}
		return iff, nil
	}
	symbol := "="
	if fn == operators.NotEquals {
		symbol = "≠"
	}
	return t.binary(cmpOp(symbol), l, r), nil
}

// index renders CEL indexing (array position or map key) with CEL's
// error-on-missing semantics via a pending isSome guard.
func (t *translator) index(args []ast.Expr) (piece, error) {
	recv, err := t.expr(args[0])
	if err != nil {
		return piece{}, err
	}
	idx, err := t.expr(args[1])
	if err != nil {
		return piece{}, err
	}
	idx = t.boolify(idx)
	_, direct := t.pathOf(args[0])
	if recv.key != nil {
		// Numeric map keys are evaluated at CEL width. guardedIndex checks
		// representability before a lookup in a narrower protobuf map.
		idx = t.numericValue(idx)
	} else if !direct || idx.num == nil || idx.num.kind != constInt || idx.num.i < 0 {
		// A nonnegative literal position can stay a Nat. Preserve the original
		// type for a computed position so lookup can check losslessness.
		idx = t.numericValue(idx)
		if recv.isSequence() && numericFamily(idx) == "" && idx.resolved() {
			return piece{}, fmt.Errorf("list index must be numeric, got %s", idx.carrier())
		}
	}
	return t.guardedIndex(recv, idx, direct), nil
}

// conditional renders the CEL ternary. The protovalidate idioms
// `c ? p : true`, `c ? true : p`, and `c ? p : false` are folded into the
// propositions a Lean author would write (c → p, c ∨ p, c ∧ p); the general
// case stays a (decidable) if-then-else.
//
// The condition must produce a Boolean value; only the selected branch
// contributes a value or an error.
func (t *translator) conditional(args []ast.Expr, use exprUse) (piece, error) {
	cond, err := t.expr(args[0])
	if err != nil {
		return piece{}, err
	}
	if cond.scalar != PathBool {
		return piece{}, errors.New("CEL conditional requires a Bool condition")
	}
	a, err := t.exprIn(args[1], use)
	if err != nil {
		return piece{}, err
	}
	b, err := t.exprIn(args[2], use)
	if err != nil {
		return piece{}, err
	}
	// Settle both carriers before Lean infers a type from either branch,
	// including when the guarded form wraps the result in Option.
	a, b = t.normalize(t.numericValue(a)), t.normalize(t.numericValue(b))
	if !a.resolved() || !b.resolved() {
		return piece{}, errors.New("unsupported: CEL conditional has an unresolved branch type")
	}
	left, right := a.valueType, b.valueType
	// A literal null arm contributes no non-null carrier. Nested choices
	// still have to agree on the type of every non-null alternative.
	if use == nullOperand {
		if left.scalar == pathNull {
			left = right
		} else if right.scalar == pathNull {
			right = left
		}
	}
	if err := checkCarriers("conditional", left, right); err != nil {
		return piece{}, err
	}
	resultType := mergeTypes(left, right)
	if use == nullOperand && (a.scalar == pathNull || b.scalar == pathNull ||
		a.nullable != nil || b.nullable != nil || resultType.isMessage()) {
		return piece{nullable: &nullableConditional{cond, a, b}, valueType: resultType}, nil
	}
	return t.joinConditional(cond, a, b, resultType)
}

func (t *translator) joinConditional(cond, a, b piece, resultType valueType) (piece, error) {
	aLit, bLit := a.boolLit, b.boolLit
	cond = t.liftProp(t.closeGuards(cond))
	fallible := cond.falsehood != nil || a.falsehood != nil || b.falsehood != nil ||
		len(a.guards) != 0 || len(b.guards) != 0
	resKind := kTerm
	switch {
	case a.kind == kProp || b.kind == kProp:
		a, b = t.liftProp(a), t.liftProp(b)
		resKind = kProp
	case a.kind == kBool && b.kind == kBool:
		resKind = kBool
	}
	if fallible && resKind != kTerm {
		a, b = t.closeGuards(a), t.closeGuards(b)
		cf := t.falseBranch(cond)
		out := t.binary(opOr, t.binary(opAnd, cond, a), t.binary(opAnd, cf, b))
		falsehood := t.binary(opOr, t.binary(opAnd, cond, t.falseBranch(a)),
			t.binary(opAnd, cf, t.falseBranch(b)))
		out.falsehood = &falsehood
		return out, nil
	}
	if fallible {
		optional := func(p piece) string {
			text := "some " + p.at(precApp+1)
			for i := len(p.guards) - 1; i >= 0; i-- {
				g := p.guards[i]
				text = g.wrap(text, "none")
			}
			return text
		}
		value := "(if " + cond.text + " then " + optional(a) + " else if " +
			t.falseBranch(cond).text + " then " + optional(b) + " else none)"
		p := t.requireSome(value, nil, resultType.elem != nil)
		p.valueType = resultType
		return p, nil
	}
	if bLit != nil {
		if *bLit {
			return piece{text: cond.at(precArrow+1) + " → " + t.liftProp(a).at(precArrow),
				prec: precArrow, kind: kProp}, nil
		}
		return t.binary(opAnd, cond, a), nil
	}
	if aLit != nil && *aLit {
		return t.binary(opOr, cond, b), nil
	}
	return piece{
		text:      "if " + cond.text + " then " + a.text + " else " + b.text,
		prec:      precLow,
		kind:      resKind,
		valueType: resultType,
	}, nil
}
