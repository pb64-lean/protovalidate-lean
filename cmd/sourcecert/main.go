package main

import (
	"fmt"
	"os"
	"strings"

	"github.com/petersonbill64/protovalidate-lean/celtolean"
)

func main() {
	fmt.Println("module\npublic import Protovalidate.Cel.SourceCompilerNumeric\npublic import Protovalidate.Cel.SourceMapObservation\npublic import Protovalidate.Cel.SourceCompilerFormats\npublic import Protovalidate.Cel.SourceCompilerTime\npublic section\nset_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false\n")
	fmt.Println("structure Sample where\n  text : String\n  count : Int64\n  optional : Option String\n")
	fmt.Println("instance sampleReflect : Cel.Source.Reflect Sample where\n  reflect value := .object \"Sample\" [(\"text\", true, Cel.Source.reflect value.text), (\"count\", true, Cel.Source.reflect value.count), (\"optional\", value.optional.isSome, Cel.Source.reflect (value.optional.getD \"\"))]\n")
	fmt.Println("inductive Choice where\n  | text (value : String)\n  | count (value : Int64)\nstructure ChoiceSample where\n  choice : Option Choice\ndef ChoiceSample.text (value : ChoiceSample) : String := match value.choice with\n  | some (.text value) => value\n  | _ => \"\"\ninstance choiceReflect : Cel.Source.Reflect ChoiceSample where\n  reflect value := .object \"ChoiceSample\" [(\"text\", (match value.choice with | some (.text _) => true | _ => false), (match value.choice with | some (.text v) => .string v | _ => .string \"\"))]\n")
	fmt.Println("inductive SampleEnum where\n  | first\n  | alias\n  | unknown (value : Int32)\ndef SampleEnum.toInt32 : SampleEnum → Int32\n  | .first | .alias => 1\n  | .unknown value => value\ninstance : Cel.Source.Reflect SampleEnum := ⟨fun value => .signed value.toInt32.toInt⟩\n")
	fmt.Println("inductive EnumChoice where\n  | tier (value : SampleEnum)\n  | text (value : String)\nstructure EnumChoiceSample where\n  choice : Option EnumChoice\ninstance enumChoiceReflect : Cel.Source.Reflect EnumChoiceSample := ⟨fun value => .object \"EnumChoiceSample\" [(\"tier\", value.choice.any (· matches .tier _), match value.choice with | some (.tier tier) => .signed tier.toInt32.toInt | _ => .signed 0)]⟩\n")
	fmt.Println("structure NestedInner where\n  count : Int64\n  deriving Inhabited\nstructure NestedMiddle where\n  inner : Option NestedInner\n  deriving Inhabited\nstructure NestedOuter where\n  middle : Option NestedMiddle\n  deriving Inhabited\ninstance nestedInnerReflect : Cel.Source.Reflect NestedInner := ⟨fun value => .object \"NestedInner\" [(\"count\", value.count != 0, .signed value.count.toInt)]⟩\ninstance nestedMiddleReflect : Cel.Source.Reflect NestedMiddle := ⟨fun value => .object \"NestedMiddle\" [(\"inner\", value.inner.isSome, match value.inner with | some inner => Cel.Source.reflect inner | none => .defaultObject \"NestedInner\")]⟩\ninstance nestedOuterReflect : Cel.Source.Reflect NestedOuter := ⟨fun value => .object \"NestedOuter\" [(\"middle\", value.middle.isSome, match value.middle with | some middle => Cel.Source.reflect middle | none => .defaultObject \"NestedMiddle\")]⟩\nclass NestedDefaults (native : Cel.Source.Primitives.Native) : Prop where\n  inner : native.defaultField \"NestedInner\" \"count\" = some (false, .signed 0)\n  middle : native.defaultField \"NestedMiddle\" \"inner\" = some (false, .defaultObject \"NestedInner\")\n")
	for index, test := range []struct {
		expression string
		carrier    string
		domain     celtolean.PathAttr
	}{
		{"this > 0", "Int64", celtolean.PathInt64},
		{"this + 1 > 0", "Int64", celtolean.PathInt64},
		{"!(this + 1 > 0)", "Int64", celtolean.PathInt64},
		{"this + 1 > 0 || true", "Int64", celtolean.PathInt64},
		{"this > 0 && this <= 10", "Int64", celtolean.PathInt64},
		{"this > 0 ? this <= 10 : true", "Int64", celtolean.PathInt64},
		{"this == '' || this.startsWith('a')", "String", 0},
		{"!this.contains('secret')", "String", 0},
		{"this.size() <= 100", "String", 0},
		{"this.all(value, value + 1 > 0)", "Array Int64", 0},
		{"this.exists(value, value > 0)", "Array Int64", 0},
		{"this[0] > 0", "Array Int64", 0},
		{"!(this[0] > 0)", "Array Int64", 0},
		{"this.text == 'ok' && this.count > 0", "Sample", 0},
		{"has(this.optional) ? this.optional.startsWith('a') : true", "Sample", 0},
		{"this != 0", "Int64", celtolean.PathInt64},
		{"this != 'ok'", "String", 0},
		{"this == 1.5", "Float", celtolean.PathDouble},
		{"this < 1.5", "Float", celtolean.PathDouble},
		{"!(this >= 1.5)", "Float", celtolean.PathDouble},
		{"this + 1.5 > 0.0", "Float", celtolean.PathDouble},
		{"this < 1.5", "Int64", celtolean.PathInt64},
		{"this == 1u", "Int64", celtolean.PathInt64},
		{"dyn(this) > 0", "Int64", celtolean.PathInt64},
		{"this.map(value, value + 1).all(value, value > 0)", "Array Int64", 0},
		{"this.map(value, value + 1).size() > 0", "Array Int64", 0},
		{"this.filter(value, value > 0).size() > 0", "Array Int64", 0},
		{"this.filter(value, value + 1 > 0).size() > 0", "Array Int64", 0},
		{"[this, this + 1].all(value, value > 0)", "Int64", celtolean.PathInt64},
		{"int(this) > 0", "String", 0},
		{"uint(this) > 0u", "String", 0},
		{"bool(this)", "String", 0},
		{"this.startsWith(b'abc')", "ByteArray", 0},
		{"this + b'a' == b'b'", "ByteArray", 0},
		{"this.isNan() || this.isInf()", "Float", celtolean.PathDouble},
		{"string(this).startsWith('1')", "Float", celtolean.PathDouble},
		{"this.isEmail() && this.isHostname()", "String", 0},
		{"this.isUri() || this.isUriRef()", "String", 0},
		{"this.isIp(4) || this.isIpPrefix(true)", "String", 0},
		{"this.isHostAndPort(true)", "String", 0},
		{"this.matches('^a+$')", "String", 0},
		{"this.isIpPrefix(4, true)", "String", 0},
		{"this >= 1", "Int32", celtolean.PathInt32},
		{"this.unique()", "Array Int64", 0},
		{"this.unique()", "Array Float", 0},
		{"this.exists_one(value, value > 0)", "Array Int64", 0},
		{"this.exists_one(value, value + 1 > 0)", "Array Int64", 0},
		{"this.existsOne(value, value > 0)", "Array Int64", 0},
		{"this.map(value, value > 0, value + 1).size() > 0", "Array Int64", 0},
		{"this.map(value, value + 1 > 0, value + 2).size() > 0", "Array Int64", 0},
		{"now <= this", "Cel.Timestamp", 0},
		{"timestamp(this) <= now", "String", 0},
		{"duration(this) <= duration(this)", "String", 0},
		{"this in ['low', 'high']", "String", 0},
		{"1 in this", "Array Int64", 0},
		{"'priority' in this", "Std.HashMap String String", celtolean.PathMapSelect},
		{"this['priority'] == 'high'", "Std.HashMap String String", celtolean.PathMapSelect},
		{"has(this.priority) ? this.priority in ['low', 'high'] : true", "Std.HashMap String String", celtolean.PathMapSelect},
		{"this.all(key, key.size() > 0)", "Std.HashMap String String", celtolean.PathMapSelect},
		{"this.exists(key, key == 'priority')", "Std.HashMap String String", celtolean.PathMapSelect},
		{"this[0].count > 0", "Array Sample", 0},
		{"this >= timestamp('2024-01-01T00:00:00Z')", "Cel.Timestamp", 0},
		{"this <= duration('1h2m3.5s')", "Cel.Duration", 0},
		{"this[0] > 0", "Array Int32", 0},
		{"1 in this", "Array Int32", 0},
		{"this in [1,2,3]", "UInt32", celtolean.PathUInt32},
		{"1.0 in this", "Array Float", 0},
		{"1u in this", "Array Int64", 0},
		{"this.size() == 0 || this[0] >= 1", "Array Int32", 0},
		{"this.text == '' || this.text.startsWith('a')", "ChoiceSample", 0},
		{"has(this.text) ? this.text.isEmail() : true", "ChoiceSample", 0},
		{"'key' in {'key': this}", "String", 0},
		{"{'key': this}['key'] == this", "String", 0},
		{"{'key': this, 'other': this}.size() > 0", "String", 0},
		{"{'key': this + 1}['key'] > 0", "Int64", celtolean.PathInt64},
		{"{'key': this, 'other': this}.all(key, key.size() > 0)", "String", 0},
		{"{'key': this, 'other': this}.exists(key, key == 'other')", "String", 0},
		{"this.unique()", "Array Int32", 0},
		{"this.unique()", "Array UInt32", 0},
		{"this.unique()", "Array Float32", 0},
		{"this.unique()", "Array SampleEnum", 0},
		{"this.size() == 8", "String", 0},
		{"1 in this", "Array SampleEnum", 0},
		{"this.middle.inner.count > 0", "NestedOuter", 0},
		{"this.size() == 0 || this[0].count <= 1000", "Array Sample", 0},
		{"this.size() == 8", "ByteArray", 0},
		{"this.size() > 0", "Std.HashMap String String", celtolean.PathMapSelect},
		{"this != 1", "Int32", celtolean.PathInt32},
		{"this != 1", "SampleEnum", celtolean.PathEnumInt},
		{"has(this.tier) ? this.tier != 1 : true", "EnumChoiceSample", 0},
	} {
		attributes := map[string]celtolean.PathAttr{}
		if test.domain != 0 {
			attributes[""] = test.domain
		}
		if test.carrier == "Array Float" {
			attributes[celtolean.IterElem("")] = celtolean.PathDouble
			attributes[celtolean.IndexElem("")] = celtolean.PathDouble
		}
		for _, scalar := range []struct {
			carrier string
			attr    celtolean.PathAttr
		}{{"Array Int32", celtolean.PathInt32}, {"Array Int64", celtolean.PathInt64},
			{"Array UInt32", celtolean.PathUInt32}, {"Array Float32", celtolean.PathFloat}, {"Array SampleEnum", celtolean.PathEnumInt}} {
			if test.carrier == scalar.carrier {
				attributes[celtolean.IterElem("")] = scalar.attr
				attributes[celtolean.IndexElem("")] = scalar.attr
			}
		}
		if test.carrier == "Array Sample" {
			attributes[celtolean.IndexElem("")+".count"] = celtolean.PathInt64
		}
		options := celtolean.Options{Var: "x", PathAttrs: attributes}
		if test.carrier == "Sample" {
			attributes["count"] = celtolean.PathInt64
			options.ThisFields = map[string]celtolean.ThisField{
				"text": {Text: "x.text", Has: "true"}, "count": {Text: "x.count", Has: "true"},
				"optional": {Text: "(x.optional.getD \"\")", Has: "x.optional.isSome"},
			}
		}
		observations := []string{"observed", "sampleReflect"}
		proofOptions := celtolean.CertificateOptions{}
		if test.carrier == "ChoiceSample" {
			observations = append(observations, "choiceReflect", "ChoiceSample.text")
			proofOptions.ObservationOneofs = []string{"x.choice"}
			proofOptions.ObservationOneofTypes = []string{"Choice"}
			options.ThisFields = map[string]celtolean.ThisField{
				"text": {Text: "x.text", Has: "(x.choice.any (· matches .text _))"},
			}
		}
		if test.carrier == "EnumChoiceSample" {
			attributes["tier"] = celtolean.PathEnumInt
			observations = append(observations, "enumChoiceReflect", "SampleEnum.toInt32")
			proofOptions.ObservationOneofs = []string{"x.choice"}
			proofOptions.ObservationOneofTypes = []string{"EnumChoice"}
			options.ThisFields = map[string]celtolean.ThisField{
				"tier": {Text: "(match x.choice with | some (.tier value) => value | _ => .unknown 0)", Has: "(x.choice.any (· matches .tier _))"},
			}
		}
		if test.carrier == "NestedOuter" {
			attributes["middle.inner.count"] = celtolean.PathInt64
			options.PathFields = map[string]celtolean.ThisField{
				"middle.inner.count": {Text: "((x.middle.getD default).inner.getD default).count"},
			}
			proofOptions.ObservationCases = []string{"x.middle", "(x.middle.getD default).inner"}
			observations = append(observations, "nestedInnerReflect", "nestedMiddleReflect", "nestedOuterReflect", "NestedDefaults.inner", "NestedDefaults.middle", "default", "Inhabited.default", "instInhabitedNestedInner.default", "instInhabitedNestedMiddle.default")
		}
		if strings.Contains(test.expression, "now") {
			observations = append(observations, "clockObserved")
		}
		proofOptions.ObservationSimp = observations
		certificate, err := celtolean.Certify(test.expression, options, proofOptions)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		fmt.Printf("theorem certificate%d (native : Cel.Source.Primitives.Native)\n", index)
		if test.carrier == "NestedOuter" {
			fmt.Println("    [NestedDefaults native]")
		}
		for _, requirement := range certificate.Requirements {
			fmt.Printf("    [%s]\n", requirement)
		}
		fmt.Printf("    (environment : Cel.Source.Environment) (x : %s)\n", test.carrier)
		if strings.Contains(test.expression, "now") {
			fmt.Println("    (clockObserved : environment \"now\" = some (.timestamp native.now))")
		}
		fmt.Println("    (observed : environment \"this\" = some (Cel.Source.reflect x)) :")
		fmt.Printf("    (%s) ↔ Cel.Source.accepts (Cel.Source.eval native %d environment %s) :=\n%s\n",
			certificate.Predicate, certificate.Source.Depth, certificate.Source.Expr, certificate.Proof)
	}
}
