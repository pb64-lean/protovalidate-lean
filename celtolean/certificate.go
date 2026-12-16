package celtolean

import (
	"fmt"
	"math"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/types"
)

// CertificateOptions identifies the proof-side native facilities and the
// original CEL environment. ObservationSimp contains descriptor projection,
// presence, default, and input-observation definitions available to Lean.
type CertificateOptions struct {
	Native      string
	Environment string
	// EvaluationTimestamp names a Lean timestamp supplied explicitly to
	// the theorem, with a Clock observation for the native environment.
	// Ordinary validator generation has no clock and rejects free `now`.
	EvaluationTimestamp   string
	ObservationSimp       []string
	ObservationCases      []string
	ObservationOneofs     []string
	ObservationOneofTypes []string
}

// CertificateDescription is checked by elaborating Proof at the proposition
// Predicate ↔ Cel.Source.accepts (Cel.Source.eval native Source.Depth env Source.Expr).
// The original parse tree, emitted predicate, and proof term are independent
// inputs to that kernel check; an incorrect translation cannot satisfy it.
type CertificateDescription struct {
	Var          string // actual Lean binder, after avoiding capture by CEL variables
	Source       *SourceDescription
	Predicate    string
	Proof        string
	Requirements []string
}

// Certify emits an original-source-indexed compositional Lean certificate.
// It does not change the executable translation or assume its correctness.
func Certify(original string, translation Options, proof CertificateOptions) (*CertificateDescription, error) {
	root, err := parseCEL(original)
	if err != nil {
		return nil, err
	}
	t := newTranslator(root, translation, proof.EvaluationTimestamp)
	t.exprTypes = make(map[int64]valueType)
	translated, err := t.translate(root, original)
	if err != nil {
		return nil, err
	}
	if proof.Native == "" {
		proof.Native = "native"
	}
	if proof.Environment == "" {
		proof.Environment = "environment"
	}
	reserveNames(t.used, proof.Native)
	reserveNames(t.used, proof.Environment)
	b := certificateBuilder{translator: t, options: proof, requirements: map[string]bool{}}
	certificate, err := b.expression(root, translated.Source.Depth, proof.Environment)
	if err != nil {
		return nil, err
	}
	certificate = certificate.asBoolean()
	var body strings.Builder
	body.WriteString("by\n  classical\n")
	body.WriteString("  let certificate := ")
	body.WriteString(certificate.text)
	body.WriteString("\n  refine Iff.trans ?_ certificate.acceptance\n")
	body.WriteString("  dsimp only [certificate, Cel.Source.Compiler.unary, Cel.Source.Compiler.binary,\n")
	body.WriteString("    Cel.Source.Compiler.memberUnary, Cel.Source.Compiler.memberBinary, Cel.Source.Compiler.asList,\n")
	body.WriteString("    Cel.Source.Compiler.floatLiteral, Cel.Source.Compiler.parsedDoubleLiteral, Cel.Source.Compiler.NumericView.value,\n")
	body.WriteString("    Cel.Source.Compiler.now,\n")
	body.WriteString("    Cel.Source.Compiler.timestampLiteral, Cel.Source.Compiler.durationLiteral,\n")
	body.WriteString("    Cel.Source.Compiler.index, Cel.Source.Compiler.Index.run, Cel.Source.ValueCertificate.index,\n")
	body.WriteString("    Cel.Source.Compiler.Unary.run, Cel.Source.Compiler.Binary.run,\n")
	body.WriteString("    Cel.Source.Compiler.ternary, Cel.Source.Compiler.memberTernary, Cel.Source.Compiler.Ternary.run,\n")
	body.WriteString("    Cel.Source.Compiler.ElementEquality.compare, Cel.toList, Cel.CollectionList.toList,\n")
	body.WriteString("    Cel.Source.Compiler.membership, Cel.Source.Compiler.Elements.values, Cel.containsBy,\n")
	body.WriteString("    Cel.Source.Compiler.MembershipEquality.compare, Cel.Source.Compiler.RecursiveEq.compare,\n")
	body.WriteString("    Cel.Source.Compiler.mapSelect, Cel.Source.Compiler.mapHas, Cel.Source.Compiler.emptyMap,\n")
	body.WriteString("    Cel.Source.Compiler.asObservedMap, Cel.Source.Compiler.AsObservedMap.observe,\n")
	body.WriteString("    Cel.Source.Compiler.ObservedMap.map, Cel.Source.Compiler.ObservedMap.rekey,\n")
	body.WriteString("    Cel.Source.Compiler.observedMapMembership, Cel.Source.Compiler.ObservedMap.ofList,\n")
	body.WriteString("    Cel.Source.Compiler.PairSequenceCertificate.nil, Cel.Source.Compiler.PairSequenceCertificate.cons, Cel.Source.Compiler.PairSequenceCertificate.finish,\n")
	body.WriteString("    Cel.Source.Compiler.all, Cel.Source.Compiler.exists,\n")
	body.WriteString("    Cel.Source.ValueCertificate.input, Cel.Source.ValueCertificate.literal,\n")
	body.WriteString("    Cel.Source.ValueCertificate.unary, Cel.Source.ValueCertificate.binary,\n")
	body.WriteString("    Cel.Source.ValueCertificate.notEqual,\n")
	body.WriteString("    Cel.Source.ValueCertificate.selectPath, Cel.Source.ValueCertificate.hasPath, Cel.Source.ValueCertificate.atSource,\n")
	body.WriteString("    Cel.Source.ValueCertificate.dyn, Cel.Source.ValueCertificate.listMap, Cel.Source.ValueCertificate.listFilter,\n")
	body.WriteString("    Cel.Source.ValueCertificate.existsOne, Cel.Source.ValueCertificate.existsOneAlias,\n")
	body.WriteString("    Cel.Source.ValueCertificate.filteredMap,\n")
	body.WriteString("    Cel.Source.SequenceCertificate.nil, Cel.Source.SequenceCertificate.cons, Cel.Source.SequenceCertificate.finish,\n")
	body.WriteString("    Cel.Source.ValueCertificate.memberUnary, Cel.Source.ValueCertificate.memberBinary,\n")
	body.WriteString("    Cel.Source.ValueCertificate.boolean, Cel.Source.BooleanCertificate.literal,\n")
	body.WriteString("    Cel.Source.BooleanCertificate.not, Cel.Source.BooleanCertificate.and,\n")
	body.WriteString("    Cel.Source.BooleanCertificate.or, Cel.Source.BooleanCertificate.value,\n")
	body.WriteString("    Cel.Source.BooleanCertificate.all, Cel.Source.BooleanCertificate.exists,\n")
	body.WriteString("    Cel.Source.ValueCertificate.map, Cel.Source.BooleanCertificate.conditional,\n")
	body.WriteString("    Cel.Source.ValueCertificate.conditional, Cel.Semantics.BooleanPredicates.literal,\n")
	body.WriteString("    Cel.Semantics.BooleanPredicates.not, Cel.Semantics.BooleanPredicates.and,\n")
	body.WriteString("    Cel.Semantics.BooleanPredicates.or, Cel.Semantics.BooleanPredicates.all,\n")
	body.WriteString("    Cel.Semantics.BooleanPredicates.any]\n")
	body.WriteString("  clear certificate\n")
	// Reduce a successful projection before its consumer (e.g. size) so
	// both sides of the certificate retain the same lookup guard.
	body.WriteString("  try simp only [Option.bind_assoc, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none]\n")
	body.WriteString("  try simp only [Cel.Source.Compiler.dynamic_array_lookup, Cel.Semantics.array_index_preserves, Cel.Semantics.list_index_preserves, Cel.Semantics.index]\n")
	body.WriteString("  try simp only [Cel.Source.Compiler.option_mapM_guard, Cel.Source.Compiler.option_mapM_some, Cel.Source.Compiler.option_filterM_guard, Cel.Source.Compiler.option_filterM_some, ← Array.isEqv_toList, Array.toList_map, Array.toList_filter, Cel.Source.Compiler.array_filter_length, Array.size_map, List.length_map]\n")
	body.WriteString("  try (solve | simp only [Cel.Source.Compiler.isEqv_listCompare, Cel.Source.Compiler.listCompare, List.length_map, List.zip_map, List.all_map, Function.comp_def, Prod.map, Array.toList_map] <;> simp_all)\n")
	if b.listMembership {
		// Normalize both comparisons under List.any before simplifying the
		// lookup guards. Otherwise simp can expose two unrelated witnesses.
		body.WriteString(`  try (solve | simp only [bind, Option.bind, pure, ↓reduceIte, Cel.Source.Compiler.AsList.toList,
    List.any_map, Function.comp_def, id_eq, Option.some.injEq, ← Array.beq_toList, Array.toList_map,
    Cel.Source.Compiler.beq_listCompare, Cel.Source.Compiler.isEqv_listCompare,
    Cel.Source.Compiler.listCompare_map_left, Cel.Source.Compiler.listCompare_map_right,
    Cel.Source.Compiler.listCompare_cons_left, Cel.Source.Compiler.listCompare_nil_left,
    Cel.Source.Compiler.numeric_equal_signed, Cel.Source.Compiler.numeric_equal_unsigned, ← Bool.beq_eq_decide_eq])
  try simp only [Cel.Source.Compiler.numeric_equal_signed, Cel.Source.Compiler.numeric_equal_unsigned,
    ← Bool.beq_eq_decide_eq, ← Cel.Source.Compiler.beq_listCompare]
`)
	}
	// Match option binds to executable lookup guards before simp expands
	// a rebuilt map's membership into dependent existential witnesses.
	body.WriteString("  try (solve | simp only [↓reduceIte, Option.bind_some, Option.map_some, Bool.true_eq_false, ← Cel.Source.Compiler.option_guard, Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq, beq_iff_eq])\n")
	body.WriteString("  repeat' (first | (solve | simp_all [Cel.Source.Compiler.option_bool_guard]) | (split <;> simp_all [Cel.Source.Compiler.option_bool_guard]))\n")
	body.WriteString("  all_goals try subst_vars\n")
	body.WriteString("  all_goals try simp_all [Cel.Source.Compiler.listCompare, Cel.Semantics.BooleanPredicates.error, Cel.uniqueBy, List.pairwise_map, Cel.floatEq, String.size, Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ← UInt32.toNat_inj, ← UInt64.toNat_inj]\n")
	body.WriteString("  all_goals try simp only [and_assoc, exists_and_left, exists_and_right, exists_eq_left]\n")
	body.WriteString("  all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq, getElem?_eq_some_iff, exists_and_left, exists_and_right, exists_eq_left]\n")
	body.WriteString("  all_goals try simp +contextual (disch := omega) [Cel.Source.Compiler.bounded_bmod, exists_prop_of_true]\n")
	body.WriteString("  all_goals try grind\n")
	body.WriteString("  all_goals try (solve | simp [← Int32.toInt_inj, ← Int64.toInt_inj, apply_ite (fun result : Option Bool => result = some true)] <;> rfl)\n")
	body.WriteString("  all_goals try rfl\n")
	// Discharge closed arithmetic guards for constant-only expressions.
	body.WriteString("  all_goals try (solve | simp_all +decide)\n")
	body.WriteString("  all_goals try (solve | simp [← Array.toList_inj])\n")
	if b.listMembership {
		body.WriteString("  all_goals try (solve | simp [← Array.eq_toArray, Array.mem_iff_getElem, eq_comm])\n")
	}
	body.WriteString("  all_goals omega\n")
	requirements := make([]string, 0, len(b.requirements))
	for requirement := range b.requirements {
		switch requirement {
		case "Cel.Source.Compiler.Clock":
			requirement += " " + proof.Native + " " + proof.EvaluationTimestamp
		case "Cel.Source.Compiler.FloatingClassification":
		default:
			requirement += " " + proof.Native
		}
		requirements = append(requirements, requirement)
	}
	sort.Strings(requirements)
	return &CertificateDescription{Var: translated.Var, Source: translated.Source, Predicate: translated.Lean, Proof: body.String(), Requirements: requirements}, nil
}

type certificatePiece struct {
	text     string
	boolean  bool
	floating bool
}

func (p certificatePiece) asBoolean() certificatePiece {
	if p.boolean {
		return p
	}
	return certificatePiece{text: "(" + p.text + ").boolean", boolean: true}
}

func (p certificatePiece) asValue() certificatePiece {
	if !p.boolean {
		return p
	}
	return certificatePiece{text: "(" + p.text + ").value"}
}

type certificateBuilder struct {
	translator     *translator
	options        CertificateOptions
	requirements   map[string]bool
	listMembership bool
}

func (b *certificateBuilder) floating(p certificatePiece) certificatePiece {
	b.requirements["Cel.Source.Compiler.Floating"] = true
	p.floating = true
	return p
}

// A read needs the same capabilities whether it is direct or follows a
// guarded lookup. Its caller also needs the terminal type for conversions.
func (b *certificateBuilder) terminal(p certificatePiece, typ valueType) certificatePiece {
	if typ.dom != nil && typ.dom.float {
		return b.floating(p)
	}
	return p
}

// The proof-side carriers are lists and maps with an explicit observation of
// source iteration order. At every join, use the executable result's widths
// and project the containers recursively without changing their reflection.
func (b *certificateBuilder) projection(typ valueType) string {
	if typ.elem == nil {
		if typ.dom != nil && typ.dom.float {
			b.requirements["Cel.Source.Compiler.Floating"] = true
		}
		return b.translator.normalize(atom("element", kTerm).typed(typ)).text
	}
	inner := b.projection(*typ.elem)
	view, binder := "Cel.Source.Compiler.AsList.toList", "element"
	if typ.key != nil {
		view, binder = "Cel.Source.Compiler.AsObservedMap.observe", "_ element"
		if key := b.projection(*typ.key); key != "element" {
			return "(" + view + " element).rekey (fun element => " + key + ") (fun element => " + inner +
				") (by intro a b; simp [UInt32.toUInt64_inj])"
		}
	}
	text := "(" + view + " element)"
	if inner != "element" {
		text += ".map (fun " + binder + " => " + inner + ")"
	}
	return text
}

func (b *certificateBuilder) collectionValue(e ast.Expr, p certificatePiece) string {
	typ := b.translator.exprTypes[e.ID()]
	// Literal entries already use the common carrier. In particular an empty
	// literal must infer its element from its siblings before typeclass search.
	if typ.elem == nil || e.Kind() == ast.ListKind || e.Kind() == ast.MapKind {
		return p.asValue().text
	}
	projection := b.projection(typ)
	return "((" + p.asValue().text + ").map (fun element => " + projection +
		") (by intro element; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect, " +
		"Cel.Source.Compiler.AsList.toList, Cel.Source.Compiler.AsObservedMap.observe, " +
		"Cel.Source.Compiler.MapObservation.direct, Cel.Source.Compiler.ObservedMap.map, " +
		"Cel.Source.Compiler.ObservedMap.rekey, List.map_map, Function.comp_def]; all_goals rfl))"
}

// Empty literals need an explicit type before Lean can choose a Reflect
// instance. Certificates observe arrays as Lists and scalars at CEL width.
func (b *certificateBuilder) projectedCarrier(typ valueType) string {
	if typ.elem == nil {
		if typ.dom != nil {
			return b.translator.widen(atom("element", kTerm).typed(typ)).dom.lean
		}
		switch typ.scalar {
		case PathBool, PathString, PathBytes:
			return typ.carrier()
		}
		return ""
	}
	inner := b.projectedCarrier(*typ.elem)
	if inner == "" {
		return ""
	}
	if typ.elem.elem != nil {
		inner = "(" + inner + ")"
	}
	if typ.key != nil {
		key := b.projectedCarrier(*typ.key)
		if key == "" {
			return ""
		}
		return "Cel.Source.Compiler.ObservedMap " + key + " " + inner
	}
	return "List " + inner
}

// Carry hints only through membership literals. A sibling's numeric type
// takes precedence because CEL permits mixed numeric comparisons.
func (b *certificateBuilder) literalElement(e ast.Expr, expected valueType) valueType {
	if expected.elem == nil {
		return valueType{}
	}
	return mergeTypes(b.translator.exprTypes[e.ID()].indexed(), expected.indexed())
}

// Project an indexed or selected element at its CEL width without changing
// the source value it reflects.
func (b *certificateBuilder) projectElement(p certificatePiece, typ valueType) certificatePiece {
	projection := b.translator.widen(atom("element", kTerm).typed(typ))
	if projection.text != "element" {
		p.text = "((" + p.text + ").map (fun element => " + projection.text +
			") (by intro element; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect]; all_goals rfl))"
	}
	return b.terminal(p, projection.valueType)
}

func (b *certificateBuilder) observation() string {
	definitions := []string{"Cel.Source.eval", "Cel.Source.primitive?", "Cel.Source.Literal.value",
		"Cel.Source.Environment.bind", "Cel.Source.Environment.forValue", "Cel.Source.select", "Cel.Source.Value.field?",
		"Cel.Source.reflect", "Cel.Source.Reflect.reflect", "Cel.Source.toExcept"}
	definitions = append(definitions, b.options.ObservationSimp...)
	return "by simp_all [" + strings.Join(definitions, ", ") + "]"
}

func (b *certificateBuilder) observedValue(e ast.Expr, fuel int, environment, value string) (certificatePiece, error) {
	source, _, err := sourceExpr(e)
	if err != nil {
		return certificatePiece{}, err
	}
	definitions := []string{"Cel.Source.eval", "Cel.Source.primitive?",
		"Cel.Source.Environment.bind", "Cel.Source.Environment.forValue", "Cel.Source.reflect", "Cel.Source.Reflect.reflect", "Cel.Source.toExcept",
		"bind", "Except.bind", "pure", "Except.pure"}
	proof := "by "
	if e.Kind() == ast.CallKind && e.AsCall().FunctionName() == "has" {
		proof += "rw [Cel.Source.eval_has]; "
	}
	for index, discriminant := range b.options.ObservationCases {
		proof += "cases observationCase" + strconv.Itoa(index) + " : " + discriminant +
			" <;> (try simp_all only [Option.getD_none, Option.getD_some]) <;> "
	}
	for index, discriminant := range b.options.ObservationOneofs {
		guard := ""
		if index < len(b.options.ObservationOneofTypes) && b.options.ObservationOneofTypes[index] != "" {
			guard = "have typed : " + b.options.ObservationOneofTypes[index] + " := oneofValue; clear typed; "
		}
		proof += "cases observationOneof" + strconv.Itoa(index) + " : " + discriminant +
			" <;> (try case' some oneofValue => " + guard + "cases oneofValue) <;> "
	}
	proof += "(try simp [" + strings.Join(definitions, ", ") + "]) <;> "
	if len(b.options.ObservationSimp) > 0 {
		proof += "(try simp_all only [" + strings.Join(b.options.ObservationSimp, ", ") + "]) <;> "
	}
	fallbackDefinitions := append(append([]string{}, definitions...), b.options.ObservationSimp...)
	reflectedDefinitions := append([]string{"Cel.Source.reflect", "Cel.Source.Reflect.reflect"}, b.options.ObservationSimp...)
	proof += "(try simp_all [Cel.Source.select, Cel.Source.Value.field?, " + strings.Join(fallbackDefinitions, ", ") +
		"]) <;> first | exact Cel.Source.RepresentsValue.some _ | (intro; simp_all [" + strings.Join(reflectedDefinitions, ", ") + "])"
	return certificatePiece{text: "(show Cel.Source.ValueCertificate " + b.options.Native + " (" + environment + ") " +
		strconv.Itoa(fuel) + " " + source + " _ from { value := some (" + value + "), correct := " +
		proof + " })"}, nil
}

// Certify a field chain on a lookup or comprehension element in one step.
// An absent intermediate field reflects as a default-object sentinel, so
// only the terminal observation must agree.
func (b *certificateBuilder) selection(e ast.Expr, fuel int, environment string, value piece, presence bool) (certificatePiece, error) {
	field := e
	if presence {
		field = e.AsCall().Args()[0]
	}
	path, dynDepth := b.translator.selectionPath(field, presence)
	root := path[0].AsSelect().Operand()
	// Root-level observation cases cannot split fields of a local binder.
	base := unwrapDyn(root)
	boundChain := len(path) > 1 && base.Kind() == ast.IdentKind && len(b.translator.bound[base.AsIdent()]) != 0
	if len(value.guards) == 0 && !boundChain {
		value = b.translator.widen(value)
		observed, err := b.observedValue(e, fuel, environment, value.text)
		return b.terminal(observed, value.valueType), err
	}
	receiver, err := b.expression(root, fuel-len(path)-dynDepth, environment)
	if err != nil {
		return certificatePiece{}, err
	}
	fields := make([]string, len(path))
	projection := atom("observedValue", kTerm)
	definitions := append([]string{"Cel.Source.selectFields", "Cel.Source.reflect", "Cel.Source.Reflect.reflect"}, b.options.ObservationSimp...)
	law := "by intro observedValue; simp only [" + strings.Join(definitions, ", ") + "]; "
	var steps []string
	for i, field := range path {
		name := field.AsSelect().FieldName()
		fields[i] = leanString(name)
		typ := b.translator.originType(b.translator.origins[field.ID()])
		deeper := i+1 < len(path)
		if presence && !deeper {
			if typ.view == nil {
				return certificatePiece{}, fmt.Errorf("cannot certify presence of unresolved field %q", name)
			}
			// Test the base field before projecting its CEL value. This keeps
			// implicit zero tests at storage width and preserves Option presence.
			projection = atom(b.translator.presenceText("observedValue", path), kBool)
			break
		}
		getter := typ.fieldGetter(projection.text, name, deeper)
		if deeper {
			raw := projection.text + "." + ProtoFieldIdent(name)
			oneof := typ.view != nil && typ.view.Oneof != ""
			if oneof {
				raw = projection.text + "." + leanIdent(typ.view.Oneof)
			} else if typ.view == nil && typ.scalar != PathMessageField {
				steps = append(steps, "(show "+getter+" = "+raw+".getD _root_.Inhabited.default from rfl)")
			}
			hyp := "field" + strconv.Itoa(i)
			law += "cases " + hyp + " : " + raw + " <;> "
			if oneof {
				law += "(try case' some payload => cases payload) <;> "
			}
			if i > 0 {
				// Reduce this receiver with the preceding presence cases.
				law += "(try simp only [" + strings.Join(steps, ", ") + ", Option.getD_none, Option.getD_some] at " + hyp + ") <;> (try contradiction) <;> "
			}
			steps = append(steps, hyp)
		}
		projection = atom(getter, kTerm).typed(typ)
	}
	projection = b.translator.widen(projection)
	definitions = append(definitions, steps...)
	definitions = append(definitions, "bind", "Except.bind")
	// Compare reflections after the presence cases have reduced the getter.
	// Reusing the original projection here would lose those reductions.
	law += "(try simp only [" + strings.Join(definitions, ", ") + "]) <;> " +
		"(try simp [Cel.Source.select, Cel.Source.Value.field?, " + strings.Join(definitions, ", ") +
		"]) <;> first | exact Cel.Source.RepresentsValue.some _ | " +
		"(intro; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect] <;> rfl)"
	var selected certificatePiece
	if presence {
		last := len(fields) - 1
		selected.text = "(Cel.Source.ValueCertificate.hasPath " + receiver.asValue().text +
			" [" + strings.Join(fields[:last], ", ") + "] " + fields[last] + " (fun observedValue => " + projection.text + ") (" + law + "))"
	} else {
		selected.text = "(Cel.Source.ValueCertificate.selectPath " + receiver.asValue().text +
			" [" + strings.Join(fields, ", ") + "] (fun observedValue => some (" + projection.text + ")) (" + law + "))"
	}
	if dynDepth > 0 {
		// The path certificate skips dyn, which consumes one unit of fuel
		// but leaves evaluation unchanged. Have Lean check that equality.
		source, _, err := sourceExpr(e)
		if err != nil {
			return certificatePiece{}, err
		}
		selected.text = "(Cel.Source.ValueCertificate.atSource " + selected.text + " " + strconv.Itoa(fuel) + " " + source + " rfl)"
	}
	return b.terminal(selected, projection.valueType), nil
}

func (b *certificateBuilder) expression(e ast.Expr, fuel int, environment string) (certificatePiece, error) {
	return b.expressionAs(e, fuel, environment, valueType{}, false)
}

func (b *certificateBuilder) expressionAs(e ast.Expr, fuel int, environment string, expected valueType, mapNeedle bool) (certificatePiece, error) {
	if fuel < 1 {
		return certificatePiece{}, fmt.Errorf("source certificate depth exhausted")
	}
	native := b.options.Native
	child := func(e ast.Expr) (certificatePiece, error) { return b.expression(e, fuel-1, environment) }
	call := func(name string, arguments ...string) certificatePiece {
		return certificatePiece{text: "(" + name + " " + strings.Join(arguments, " ") + ")"}
	}
	switch e.Kind() {
	case ast.LiteralKind:
		source, _, err := sourceExpr(e)
		if err != nil {
			return certificatePiece{}, err
		}
		literal := strings.TrimSuffix(strings.TrimPrefix(source, "(.literal ("), "))")
		var value string
		law := "(by rfl)"
		switch v := e.AsLiteral().(type) {
		case types.Bool:
			p := call("Cel.Source.BooleanCertificate.literal", native, "("+environment+")",
				strconv.Itoa(fuel-1), strconv.FormatBool(bool(v)))
			p.boolean = true
			return p, nil
		case types.Int:
			value = "(" + strconv.FormatInt(int64(v), 10) + " : Int64)"
		case types.Uint:
			value = "(" + strconv.FormatUint(uint64(v), 10) + " : UInt64)"
		case types.Double:
			return b.floating(call("Cel.Source.Compiler.floatLiteral", native, "("+environment+")", strconv.Itoa(fuel-1),
				fmt.Sprintf("0x%016x", math.Float64bits(float64(v))))), nil
		case types.String:
			value = leanString(string(v))
		case types.Bytes:
			value = "(" + leanBytes([]byte(v)).text + ")"
			law = "(by simp [Cel.Source.reflect, Cel.Source.Reflect.reflect, Cel.Source.Literal.value, Cel.Source.Primitives.bytes_toList])"
		case types.Null:
			value = "Cel.Source.Compiler.NullValue.null"
		default:
			return certificatePiece{}, fmt.Errorf("source certificate literal bridge not installed for %T", v)
		}
		return call("Cel.Source.ValueCertificate.literal", native, "("+environment+")",
			strconv.Itoa(fuel-1), "("+literal+")", value, law), nil
	case ast.IdentKind:
		name := e.AsIdent()
		if name == "now" && len(b.translator.bound[name]) == 0 {
			b.requirements["Cel.Source.Compiler.Clock"] = true
			return call("Cel.Source.Compiler.now", native, b.options.EvaluationTimestamp,
				"("+environment+")", strconv.Itoa(fuel-1), "("+b.observation()+")"), nil
		}
		value, err := b.translator.ident(name)
		if err != nil {
			return certificatePiece{}, err
		}
		value = b.translator.widen(value)
		piece := call("Cel.Source.ValueCertificate.input", native, "("+environment+")",
			strconv.Itoa(fuel-1), leanString(name), "("+value.text+")", "("+b.observation()+")")
		return b.terminal(piece, value.valueType), nil
	case ast.SelectKind:
		selection := e.AsSelect()
		if typ := b.translator.exprTypes[selection.Operand().ID()]; typ.key != nil {
			receiver, err := child(selection.Operand())
			if err != nil {
				return certificatePiece{}, err
			}
			selected := call("Cel.Source.Compiler.mapSelect", receiver.asValue().text, leanString(selection.FieldName()))
			return b.projectElement(selected, typ.indexed()), nil
		}
		value, err := b.translator.selectExpr(selection, false)
		if err != nil {
			return certificatePiece{}, err
		}
		return b.selection(e, fuel, environment, value, false)
	case ast.ListKind:
		items := e.AsList().Elements()
		elem := b.literalElement(e, expected)
		// Only a list of empty maps can use the size-only map comparison.
		// Mixed lists must retain the common ObservedMap carrier.
		emptyMaps := mapNeedle && !slices.ContainsFunc(items, func(item ast.Expr) bool {
			item = unwrapDyn(item)
			return item.Kind() != ast.MapKind || len(item.AsMap().Entries()) != 0
		})
		nilName := "Cel.Source.SequenceCertificate.nil"
		if len(items) == 0 {
			if carrier := b.projectedCarrier(elem); carrier != "" {
				nilName += " (α := " + carrier + ")"
			}
		}
		sequence := call(nilName, native, "("+environment+")", strconv.Itoa(fuel-1))
		for index := len(items) - 1; index >= 0; index-- {
			item, err := b.expressionAs(items[index], fuel-1, environment, elem, false)
			if err != nil {
				return certificatePiece{}, err
			}
			value := b.collectionValue(items[index], item)
			if emptyMaps {
				value = call("Cel.Source.Compiler.emptyMap", value, "rfl").text
			}
			sequence = call("Cel.Source.SequenceCertificate.cons", value, sequence.text)
		}
		return certificatePiece{text: "(" + sequence.text + ").finish"}, nil
	case ast.MapKind:
		entries := e.AsMap().Entries()
		nilName := "Cel.Source.Compiler.PairSequenceCertificate.nil"
		if len(entries) == 0 && expected.key != nil {
			key, value := b.projectedCarrier(*expected.key), b.projectedCarrier(expected.indexed())
			if key != "" && value != "" {
				nilName += " (α := " + key + ") (β := " + value + ")"
			}
		}
		elem := b.literalElement(e, expected)
		sequence := call(nilName, native, "("+environment+")", strconv.Itoa(fuel-1))
		for index := len(entries) - 1; index >= 0; index-- {
			entry := entries[index].AsMapEntry()
			key, err := child(entry.Key())
			if err != nil {
				return certificatePiece{}, err
			}
			value, err := b.expressionAs(entry.Value(), fuel-1, environment, elem, false)
			if err != nil {
				return certificatePiece{}, err
			}
			sequence = call("Cel.Source.Compiler.PairSequenceCertificate.cons", key.asValue().text, b.collectionValue(entry.Value(), value), sequence.text)
		}
		return certificatePiece{text: "(" + sequence.text + ").finish"}, nil
	case ast.CallKind:
		c := e.AsCall()
		name, args := c.FunctionName(), c.Args()
		member := c.IsMemberFunction()
		if name == "has" {
			if len(args) == 1 && args[0].Kind() == ast.SelectKind {
				selection := args[0].AsSelect()
				if typ := b.translator.exprTypes[selection.Operand().ID()]; typ.key != nil {
					receiver, err := child(selection.Operand())
					if err != nil {
						return certificatePiece{}, err
					}
					return call("Cel.Source.Compiler.mapHas", receiver.asValue().text, leanString(selection.FieldName())), nil
				}
			}
			value, err := b.translator.function(c)
			if err != nil {
				return certificatePiece{}, err
			}
			return b.selection(e, fuel, environment, value, true)
		}
		if member && (name == "all" || name == "exists" || name == "map" || name == "filter" || name == "exists_one" || name == "existsOne") &&
			(len(args) == 2 || (name == "map" && len(args) == 3)) && args[0].Kind() == ast.IdentKind {
			receiver, err := child(c.Target())
			if err != nil {
				return certificatePiece{}, err
			}
			variable := args[0].AsIdent()
			emitted := freshName(variable, b.translator.used)
			b.translator.used[emitted] = true
			_, direct := b.translator.pathOf(c.Target())
			typ := b.translator.exprTypes[c.Target().ID()].iterated()
			b.translator.bound[variable] = append(b.translator.bound[variable], binding{lean: emitted, direct: direct, typ: typ})
			defer func() {
				b.translator.bound[variable] = b.translator.bound[variable][:len(b.translator.bound[variable])-1]
			}()
			bodyEnvironment := "Cel.Source.Environment.bind (" + environment + ") " + leanString(variable) + " (Cel.Source.reflect " + leanIdent(emitted) + ")"
			body, err := b.expression(args[1], fuel-1, bodyEnvironment)
			if err != nil {
				return certificatePiece{}, err
			}
			bodySource, _, err := sourceExpr(args[1])
			if err != nil {
				return certificatePiece{}, err
			}
			if name == "map" && len(args) == 3 {
				mapped, err := b.expression(args[2], fuel-1, bodyEnvironment)
				if err != nil {
					return certificatePiece{}, err
				}
				mappedSource, _, err := sourceExpr(args[2])
				if err != nil {
					return certificatePiece{}, err
				}
				return call("Cel.Source.ValueCertificate.filteredMap",
					"(Cel.Source.Compiler.asList "+receiver.asValue().text+")", leanString(variable), bodySource, mappedSource,
					"(fun "+leanIdent(emitted)+" => "+body.asValue().text+")",
					"(fun "+leanIdent(emitted)+" => "+b.collectionValue(args[2], mapped)+")"), nil
			}
			constructor := "Cel.Source.BooleanCertificate." + name
			if name == "map" {
				constructor = "Cel.Source.ValueCertificate.listMap"
				body.text = b.collectionValue(args[1], body)
			} else if name == "filter" {
				constructor = "Cel.Source.ValueCertificate.listFilter"
				body = body.asValue()
			} else if name == "exists_one" || name == "existsOne" {
				constructor = "Cel.Source.ValueCertificate.existsOne"
				if name == "existsOne" {
					constructor += "Alias"
				}
				body = body.asValue()
			} else {
				body = body.asBoolean()
			}
			p := call(constructor,
				"(Cel.Source.Compiler.asList "+receiver.asValue().text+")", leanString(variable), bodySource,
				"(fun "+leanIdent(emitted)+" => "+body.text+")")
			if name == "all" || name == "exists" {
				p = call("Cel.Source.Compiler."+name, receiver.asValue().text, leanString(variable), bodySource,
					"(fun "+leanIdent(emitted)+" => "+body.text+")")
			}
			p.boolean = name == "all" || name == "exists"
			return p, nil
		}
		if member {
			args = append([]ast.Expr{c.Target()}, args...)
		}
		if name == "double" && len(args) == 1 && b.translator.exprTypes[args[0].ID()].dom == nil {
			b.requirements["Cel.Source.Compiler.FloatingParsing"] = true
			if literal, ok := stringLiteral(args[0]); ok && !member {
				result := "none"
				if value, valid := parseDouble(literal); valid {
					result = fmt.Sprintf("(some 0x%016x)", math.Float64bits(value))
				}
				return b.floating(call("Cel.Source.Compiler.parsedDoubleLiteral", native, "("+environment+")",
					strconv.Itoa(fuel-2), leanString(literal), result, "(by decide +kernel)")), nil
			}
		}
		if (name == "timestamp" || name == "duration") && len(args) == 1 && !member {
			if literal, ok := stringLiteral(args[0]); ok {
				fold := foldTimestamp
				if name == "duration" {
					fold = foldDuration
				}
				value, err := fold(literal)
				if err != nil {
					return certificatePiece{}, err
				}
				b.requirements["Cel.Source.Compiler.TimeParsing"] = true
				return call("Cel.Source.Compiler."+name+"Literal", native, "("+environment+")", strconv.Itoa(fuel-2),
					leanString(literal), "("+value.text+")", "(by decide +kernel)"), nil
			}
		}
		if name == "dyn" && !member && len(args) == 1 {
			value, err := b.expressionAs(args[0], fuel-1, environment, expected, mapNeedle)
			if err != nil {
				return certificatePiece{}, err
			}
			return certificatePiece{text: "(" + value.asValue().text + ").dyn", floating: value.floating}, nil
		}
		if name == "!_" && len(args) == 1 {
			value, err := child(args[0])
			if err != nil {
				return certificatePiece{}, err
			}
			return certificatePiece{text: "(" + value.asBoolean().text + ").not", boolean: true}, nil
		}
		if (name == "_&&_" || name == "_||_") && len(args) == 2 {
			left, err := child(args[0])
			if err != nil {
				return certificatePiece{}, err
			}
			right, err := child(args[1])
			if err != nil {
				return certificatePiece{}, err
			}
			operation := "and"
			if name == "_||_" {
				operation = "or"
			}
			p := call("Cel.Source.BooleanCertificate."+operation, left.asBoolean().text, right.asBoolean().text)
			p.boolean = true
			return p, nil
		}
		if name == "_?_:_" && len(args) == 3 {
			// A null test can be distributed over branches in the predicate.
			// ValueCertificate.conditional still needs a single reflected type.
			if isNull(args[1]) != isNull(args[2]) {
				return certificatePiece{}, fmt.Errorf("unsupported: source certificate for a nullable conditional")
			}
			parts := make([]string, 3)
			var yes, no certificatePiece
			for index, arg := range args {
				part, err := child(arg)
				if err != nil {
					return certificatePiece{}, err
				}
				parts[index] = b.collectionValue(arg, part)
				if index == 1 {
					yes = part
				}
				if index == 2 {
					no = part
				}
			}
			result := call("Cel.Source.ValueCertificate.conditional", parts...)
			result.floating = yes.floating || no.floating
			return result, nil
		}
		if name == "_[_]" && len(args) == 2 {
			receiver, err := child(args[0])
			if err != nil {
				return certificatePiece{}, err
			}
			position, err := child(args[1])
			if err != nil {
				return certificatePiece{}, err
			}
			indexed := call("Cel.Source.Compiler.index", receiver.asValue().text, position.asValue().text)
			return b.projectElement(indexed, b.translator.exprTypes[args[0].ID()].indexed()), nil
		}
		if (name == "@in" || name == "_in_") && len(args) == 2 {
			itemType, collectionType := b.translator.exprTypes[args[0].ID()], b.translator.exprTypes[args[1].ID()]
			item, err := b.expressionAs(args[0], fuel-1, environment, collectionType.iterated(), false)
			if err != nil {
				return certificatePiece{}, err
			}
			var hint valueType
			if collectionType.key == nil {
				hint = arrayOf(itemType)
			}
			collection, err := b.expressionAs(args[1], fuel-1, environment, hint, itemType.key != nil)
			if err != nil {
				return certificatePiece{}, err
			}
			needle := b.collectionValue(args[0], item)
			if collectionType.key != nil {
				// Membership observes only the keys. Compare those at their
				// original widths without rebuilding the map or its values.
				values := "(Cel.Source.Compiler.asObservedMap " + collection.asValue().text + ")"
				return call("Cel.Source.Compiler.observedMapMembership", needle, values, leanString(name), "(by simp)"), nil
			}
			if itemType.elem != nil {
				b.listMembership = true
				if e := unwrapDyn(args[0]); e.Kind() == ast.ListKind && len(e.AsList().Elements()) == 0 {
					if carrier := b.projectedCarrier(collectionType.iterated()); carrier != "" {
						needle = "(α := " + carrier + ") " + needle
					}
				}
			}
			return call("Cel.Source.Compiler.membership", needle, b.collectionValue(args[1], collection),
				leanString(name), "(by simp)"), nil
		}
		operations := map[string]string{"_+_": "add", "_-_": "sub", "_*_": "mul", "_/_": "div", "_%_": "mod",
			"-_": "neg", "_==_": "equal", "_<_": "less", "_<=_": "lessEqual", "_>_": "greater", "_>=_": "greaterEqual",
			"_!=_": "equal",
			"size": "size", "int": "toInt", "uint": "toUInt", "string": "toString", "bool": "toBool", "bytes": "toBytes", "double": "toDouble",
			"contains": "contains", "startsWith": "startsWith", "endsWith": "endsWith", "matches": "matches",
			"isEmail": "isEmail", "isHostname": "isHostname", "isUri": "isUri", "isUriRef": "isUriRef", "isIp": "isIp", "isIpPrefix": "isIpPrefix",
			"isHostAndPort": "isHostAndPort", "isNan": "isNan", "isInf": "isInf", "unique": "unique", "timestamp": "timestamp", "duration": "duration"}
		operation, ok := operations[name]
		if !ok || len(args) < 1 || len(args) > 3 {
			return certificatePiece{}, fmt.Errorf("source certificate operator bridge not installed for %s", name)
		}
		parts := make([]string, 0, len(args)+3)
		floating := false
		for index, arg := range args {
			if name == "matches" && index == len(args)-1 {
				pattern, valid := stringLiteral(arg)
				if !valid {
					return certificatePiece{}, fmt.Errorf("source regex certificate requires a literal pattern")
				}
				literal := leanString(pattern)
				part := call("Cel.Source.ValueCertificate.literal", native, "("+environment+")",
					strconv.Itoa(fuel-2), "(.string "+literal+")",
					"(⟨"+literal+", by decide +kernel⟩ : Cel.Source.Compiler.RegexPattern)", "rfl")
				parts = append(parts, part.text)
				continue
			}
			part, err := child(arg)
			if err != nil {
				return certificatePiece{}, err
			}
			value := part.asValue().text
			if operation == "equal" || operation == "unique" {
				value = b.collectionValue(arg, part)
			}
			parts = append(parts, value)
			floating = floating || part.floating
		}
		if name == "isNan" || name == "isInf" {
			b.requirements["Cel.Source.Compiler.FloatingClassification"] = true
		}
		if name == "timestamp" || name == "duration" {
			b.requirements["Cel.Source.Compiler.TimeParsing"] = true
		}
		if name == "string" && floating {
			b.requirements["Cel.Source.Compiler.FloatingText"] = true
		}
		if name == "matches" || name == "isEmail" || name == "isHostname" || name == "isUri" ||
			name == "isUriRef" || name == "isIp" || name == "isIpPrefix" || name == "isHostAndPort" {
			b.requirements["Cel.Source.Compiler.Recognizes"] = true
		}
		originalName := name
		if name == "_!=_" {
			name = "_==_"
		}
		parts = append(parts, leanString(name), "."+operation, "rfl")
		arity := "unary"
		if len(args) == 2 {
			arity = "binary"
		} else if len(args) == 3 {
			arity = "ternary"
		}
		if member {
			arity = "member" + strings.ToUpper(arity[:1]) + arity[1:]
		}
		compiled := call("Cel.Source.Compiler."+arity, parts...)
		if name == "double" || (floating && (operation == "add" || operation == "sub" || operation == "mul" ||
			operation == "div" || operation == "neg")) {
			compiled = b.floating(compiled)
		}
		if originalName == "_!=_" {
			compiled.text = "(" + compiled.text + ").notEqual"
		}
		return compiled, nil
	default:
		return certificatePiece{}, fmt.Errorf("source certificate node bridge not installed for %v", e.Kind())
	}
}
