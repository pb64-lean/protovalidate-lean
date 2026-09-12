package celtolean

import (
	"fmt"
	"math"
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
	Native                string
	Environment           string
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
	Source       *SourceDescription
	Predicate    string
	Proof        string
	Requirements []string
}

// Certify emits an original-source-indexed compositional Lean certificate.
// It does not change the executable translation or assume its correctness.
func Certify(original string, translation Options, proof CertificateOptions) (*CertificateDescription, error) {
	translated, err := Translate(original, translation)
	if err != nil {
		return nil, err
	}
	root, err := parseCEL(original)
	if err != nil {
		return nil, err
	}
	if proof.Native == "" {
		proof.Native = "native"
	}
	if proof.Environment == "" {
		proof.Environment = "environment"
	}
	used := map[string]bool{}
	collectIdents(root, used)
	t := &translator{varName: translated.Var, varRoot: strings.SplitN(translated.Var, ".", 2)[0],
		thisFields: translation.ThisFields, pathFields: translation.PathFields,
		pathAttrs: translation.PathAttrs, used: used, bound: map[string][]binding{},
		warned: map[string]bool{}, regexes: map[string]bool{}}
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
	body.WriteString("    Cel.Source.Compiler.floatLiteral, Cel.Source.Compiler.NumericView.value,\n")
	body.WriteString("    Cel.Source.Compiler.now,\n")
	body.WriteString("    Cel.Source.Compiler.timestampLiteral, Cel.Source.Compiler.durationLiteral,\n")
	body.WriteString("    Cel.Source.Compiler.index, Cel.Source.Compiler.Index.run, Cel.Source.ValueCertificate.index,\n")
	body.WriteString("    Cel.Source.Compiler.Unary.run, Cel.Source.Compiler.Binary.run,\n")
	body.WriteString("    Cel.Source.Compiler.ternary, Cel.Source.Compiler.memberTernary, Cel.Source.Compiler.Ternary.run,\n")
	body.WriteString("    Cel.Source.Compiler.ElementEquality.compare, Cel.toList, Cel.CollectionList.toList,\n")
	body.WriteString("    Cel.Source.Compiler.membership, Cel.Source.Compiler.Elements.values, Cel.containsBy,\n")
	body.WriteString("    Cel.Source.Compiler.MembershipEquality.compare,\n")
	body.WriteString("    Cel.Source.Compiler.mapSelect, Cel.Source.Compiler.mapHas,\n")
	body.WriteString("    Cel.Source.Compiler.observedMapMembership, Cel.Source.Compiler.ObservedMap.ofList,\n")
	body.WriteString("    Cel.Source.Compiler.PairSequenceCertificate.nil, Cel.Source.Compiler.PairSequenceCertificate.cons, Cel.Source.Compiler.PairSequenceCertificate.finish,\n")
	body.WriteString("    Cel.Source.Compiler.all, Cel.Source.Compiler.exists,\n")
	body.WriteString("    Cel.Source.ValueCertificate.input, Cel.Source.ValueCertificate.literal,\n")
	body.WriteString("    Cel.Source.ValueCertificate.unary, Cel.Source.ValueCertificate.binary,\n")
	body.WriteString("    Cel.Source.ValueCertificate.notEqual,\n")
	body.WriteString("    Cel.Source.ValueCertificate.select,\n")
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
	body.WriteString("  try simp only [Option.bind_some, Option.bind_none, Option.map_some, Option.map_none]\n")
	body.WriteString("  try simp only [Cel.Semantics.array_index_preserves, Cel.Semantics.list_index_preserves, Cel.Semantics.index]\n")
	body.WriteString("  try simp only [Cel.Source.Compiler.option_mapM_guard, Cel.Source.Compiler.option_filterM_guard, Cel.Source.Compiler.option_filterM_some, Array.toList_map, Array.toList_filter, Cel.Source.Compiler.array_filter_length, Array.size_map, List.length_map]\n")
	body.WriteString("  repeat' (first | (solve | simp_all) | (split <;> simp_all))\n")
	body.WriteString("  all_goals try subst_vars\n")
	body.WriteString("  all_goals try simp_all [Cel.Semantics.BooleanPredicates.error, Cel.uniqueBy, List.pairwise_map, Cel.floatEq, String.size, Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ← UInt32.toNat_inj, ← UInt64.toNat_inj]\n")
	body.WriteString("  all_goals try simp only [and_assoc, exists_and_left, exists_and_right, exists_eq_left]\n")
	body.WriteString("  all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq, getElem?_eq_some_iff, exists_and_left, exists_and_right, exists_eq_left]\n")
	body.WriteString("  all_goals try simp +contextual (disch := omega) [Cel.Source.Compiler.bounded_bmod, exists_prop_of_true]\n")
	body.WriteString("  all_goals try grind\n")
	body.WriteString("  all_goals try (solve | simp [← Int32.toInt_inj, ← Int64.toInt_inj] <;> rfl)\n")
	body.WriteString("  all_goals try rfl\n")
	body.WriteString("  all_goals omega\n")
	requirements := make([]string, 0, len(b.requirements))
	for requirement := range b.requirements {
		if requirement != "Cel.Source.Compiler.FloatingClassification" {
			requirement += " " + proof.Native
		}
		requirements = append(requirements, requirement)
	}
	sort.Strings(requirements)
	return &CertificateDescription{Source: translated.Source, Predicate: translated.Lean, Proof: body.String(), Requirements: requirements}, nil
}

type certificatePiece struct {
	text        string
	boolean     bool
	floating    bool
	observedMap bool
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
	translator   *translator
	options      CertificateOptions
	requirements map[string]bool
}

func (b *certificateBuilder) floating(p certificatePiece) certificatePiece {
	b.requirements["Cel.Source.Compiler.Floating"] = true
	p.floating = true
	return p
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

func (b *certificateBuilder) expression(e ast.Expr, fuel int, environment string) (certificatePiece, error) {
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
			value = "(none : Option Int64)"
		default:
			return certificatePiece{}, fmt.Errorf("source certificate literal bridge not installed for %T", v)
		}
		return call("Cel.Source.ValueCertificate.literal", native, "("+environment+")",
			strconv.Itoa(fuel-1), "("+literal+")", value, law), nil
	case ast.IdentKind:
		name := e.AsIdent()
		if name == "now" {
			b.requirements["Cel.Source.Compiler.Clock"] = true
			return call("Cel.Source.Compiler.now", native, "("+environment+")", strconv.Itoa(fuel-1), "("+b.observation()+")"), nil
		}
		value, err := b.translator.ident(name)
		if err != nil {
			return certificatePiece{}, err
		}
		value = b.translator.widen(value)
		piece := call("Cel.Source.ValueCertificate.input", native, "("+environment+")",
			strconv.Itoa(fuel-1), leanString(name), "("+value.text+")", "("+b.observation()+")")
		if value.dom != nil && value.dom.float {
			piece = b.floating(piece)
		}
		return piece, nil
	case ast.SelectKind:
		selection := e.AsSelect()
		if path, known := b.translator.pathOf(selection.Operand()); known && b.translator.pathAttrs[path] == PathMapSelect {
			receiver, err := child(selection.Operand())
			if err != nil {
				return certificatePiece{}, err
			}
			return call("Cel.Source.Compiler.mapSelect", receiver.asValue().text, leanString(selection.FieldName())), nil
		}
		value, err := b.translator.selectExpr(e.AsSelect(), false)
		if err != nil {
			return certificatePiece{}, err
		}
		if len(value.guards) > 0 {
			receiver, err := child(selection.Operand())
			if err != nil {
				return certificatePiece{}, err
			}
			path, known := b.translator.pathOf(e)
			projection := piece{text: "observedValue." + leanIdent(selection.FieldName()), prec: precAtom, kind: kTerm}
			projection = b.translator.widen(b.translator.applyPathAttr(projection, path, known))
			law := "by intro observedValue; simp only [Cel.Source.reflect, Cel.Source.Reflect.reflect]; "
			if len(b.options.ObservationSimp) > 0 {
				law += "(try simp only [" + strings.Join(b.options.ObservationSimp, ", ") + "]); "
			}
			law += "simpa [Cel.Source.select, Cel.Source.Value.field?, Cel.Source.reflect, Cel.Source.Reflect.reflect] using Cel.Source.RepresentsValue.some (" + projection.text + ")"
			return call("Cel.Source.ValueCertificate.select", receiver.asValue().text,
				leanString(selection.FieldName()), "false", "(fun observedValue => some ("+projection.text+"))", "("+law+")"), nil
		}
		value = b.translator.widen(value)
		piece, err := b.observedValue(e, fuel, environment, value.text)
		if value.dom != nil && value.dom.float {
			piece = b.floating(piece)
		}
		return piece, err
	case ast.ListKind:
		sequence := call("Cel.Source.SequenceCertificate.nil", native, "("+environment+")", strconv.Itoa(fuel-1))
		items := e.AsList().Elements()
		for index := len(items) - 1; index >= 0; index-- {
			item, err := child(items[index])
			if err != nil {
				return certificatePiece{}, err
			}
			sequence = call("Cel.Source.SequenceCertificate.cons", item.asValue().text, sequence.text)
		}
		return certificatePiece{text: "(" + sequence.text + ").finish"}, nil
	case ast.MapKind:
		sequence := call("Cel.Source.Compiler.PairSequenceCertificate.nil", native, "("+environment+")", strconv.Itoa(fuel-1))
		entries := e.AsMap().Entries()
		for index := len(entries) - 1; index >= 0; index-- {
			entry := entries[index].AsMapEntry()
			key, err := child(entry.Key())
			if err != nil {
				return certificatePiece{}, err
			}
			value, err := child(entry.Value())
			if err != nil {
				return certificatePiece{}, err
			}
			sequence = call("Cel.Source.Compiler.PairSequenceCertificate.cons", key.asValue().text, value.asValue().text, sequence.text)
		}
		return certificatePiece{text: "(" + sequence.text + ").finish", observedMap: true}, nil
	case ast.CallKind:
		c := e.AsCall()
		name, args := c.FunctionName(), c.Args()
		member := c.IsMemberFunction()
		if member && name == "unique" {
			if path, known := b.translator.pathOf(c.Target()); known {
				if domain := b.translator.pathAttrs[IterElem(path)].domain(); domain != nil && domain.float {
					b.requirements["Cel.Source.Compiler.Floating"] = true
				}
				projection := b.translator.widen(b.translator.applyPathAttr(atom("element", kTerm), IterElem(path), true))
				if projection.text != "element" {
					receiver, err := child(c.Target())
					if err != nil {
						return certificatePiece{}, err
					}
					view := "((Cel.Source.Compiler.asList " + receiver.asValue().text + ").map " +
						"(fun values => values.map (fun element => " + projection.text + ")) " +
						"(by intro values; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect, List.map_map]; all_goals rfl))"
					return call("Cel.Source.Compiler.memberUnary", view, leanString(name), ".unique", "rfl"), nil
				}
			}
		}
		if name == "has" {
			if len(args) == 1 && args[0].Kind() == ast.SelectKind {
				selection := args[0].AsSelect()
				if path, known := b.translator.pathOf(selection.Operand()); known && b.translator.pathAttrs[path] == PathMapSelect {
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
			if len(value.guards) > 0 {
				return certificatePiece{}, fmt.Errorf("source certificate guarded presence bridge not installed")
			}
			return b.observedValue(e, fuel, environment, value.text)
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
			path, known := b.translator.pathOf(c.Target())
			b.translator.bound[variable] = append(b.translator.bound[variable], binding{lean: emitted, path: IterElem(path), known: known})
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
					"(fun "+leanIdent(emitted)+" => "+mapped.asValue().text+")"), nil
			}
			constructor := "Cel.Source.BooleanCertificate." + name
			if name == "map" {
				constructor = "Cel.Source.ValueCertificate.listMap"
				body = body.asValue()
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
			value, err := child(args[0])
			if err != nil {
				return certificatePiece{}, err
			}
			return certificatePiece{text: "(" + value.asValue().text + ").dyn", floating: value.floating, observedMap: value.observedMap}, nil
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
			parts := make([]string, 3)
			var yes, no certificatePiece
			for index, arg := range args {
				part, err := child(arg)
				if err != nil {
					return certificatePiece{}, err
				}
				parts[index] = part.asValue().text
				if index == 1 {
					yes = part
				}
				if index == 2 {
					no = part
				}
			}
			result := call("Cel.Source.ValueCertificate.conditional", parts...)
			result.floating = yes.floating || no.floating
			result.observedMap = yes.observedMap && no.observedMap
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
			path, known := b.translator.pathOf(e)
			projection := b.translator.widen(b.translator.applyPathAttr(atom("element", kTerm), path, known))
			if projection.text != "element" {
				indexed.text = "((" + indexed.text + ").map (fun element => " + projection.text +
					") (by intro element; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect]; all_goals rfl))"
			}
			if projection.dom != nil && projection.dom.float {
				indexed = b.floating(indexed)
			}
			return indexed, nil
		}
		if (name == "@in" || name == "_in_") && len(args) == 2 {
			item, err := child(args[0])
			if err != nil {
				return certificatePiece{}, err
			}
			collection, err := child(args[1])
			if err != nil {
				return certificatePiece{}, err
			}
			if path, known := b.translator.pathOf(args[1]); known && b.translator.pathAttrs[IterElem(path)] == PathEnumInt {
				collection.text = "((Cel.Source.Compiler.asList " + collection.asValue().text + ").map " +
					"(fun values => values.map (fun element => element.toInt32.toInt64)) " +
					"(by intro values; simp [Cel.Source.reflect, Cel.Source.Reflect.reflect, List.map_map]; all_goals rfl))"
			}
			compiler := "Cel.Source.Compiler.membership"
			if collection.observedMap {
				compiler = "Cel.Source.Compiler.observedMapMembership"
			}
			return call(compiler, item.asValue().text, collection.asValue().text,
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
			parts = append(parts, part.asValue().text)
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
