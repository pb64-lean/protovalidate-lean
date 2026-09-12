// semanticcorpus emits executable checks of actual translations against the
// pinned CEL scalar operators. The cases exercise runtime values, including
// errors; the generated predicates are evaluated by Lean's compiled runtime.
package main

import (
	"fmt"
	"math"
	"os"
	"time"

	"github.com/google/cel-go/cel"
	"github.com/google/cel-go/common/types"
	"github.com/google/cel-go/common/types/ref"
	"github.com/petersonbill64/protovalidate-lean/celtolean"
)

type sample struct {
	name, expression, leanType, leanValue string
	domain                                celtolean.PathAttr
	want                                  ref.Val
}

func evaluated(name, expression, leanType, leanValue string, domain celtolean.PathAttr, input any) sample {
	env, err := cel.NewEnv(cel.Variable("this", cel.DynType))
	if err != nil {
		panic(err)
	}
	ast, issues := env.Compile(expression)
	if issues.Err() != nil {
		panic(fmt.Sprintf("%s: %v", name, issues.Err()))
	}
	program, err := env.Program(ast)
	if err != nil {
		panic(err)
	}
	result, _, err := program.Eval(map[string]any{"this": input})
	if err != nil && !types.IsError(result) {
		panic(fmt.Sprintf("%s: %v", name, err))
	}
	return sample{name, expression, leanType, leanValue, domain, result}
}

func main() {
	intResult := func(a, b int64, modulo bool) ref.Val {
		if modulo {
			return types.Int(a).Modulo(types.Int(b))
		}
		return types.Int(a).Divide(types.Int(b))
	}
	samples := []sample{
		{"division_zero", "this / 0 == 0", "Int64", "1", celtolean.PathInt64, intResult(1, 0, false).Equal(types.Int(0))},
		{"division_overflow", "this / -1 == this", "Int64", "(-9223372036854775808)", celtolean.PathInt64, intResult(math.MinInt64, -1, false).Equal(types.Int(math.MinInt64))},
		{"division_negative", "this / 2 == -3", "Int64", "(-7)", celtolean.PathInt64, intResult(-7, 2, false).Equal(types.Int(-3))},
		{"division_i32_widening", "this / -1 == 2147483648", "Int32", "(-2147483648)", celtolean.PathInt32, intResult(math.MinInt32, -1, false).Equal(types.Int(2147483648))},
		{"modulo_zero", "this % 0 == this", "Int64", "1", celtolean.PathInt64, intResult(1, 0, true).Equal(types.Int(1))},
		{"modulo_overflow", "this % -1 == 0", "Int64", "(-9223372036854775808)", celtolean.PathInt64, intResult(math.MinInt64, -1, true).Equal(types.Int(0))},
		{"modulo_negative", "this % 2 == -1", "Int64", "(-7)", celtolean.PathInt64, intResult(-7, 2, true).Equal(types.Int(-1))},
		{"uint_division_zero", "this / 0u == 0u", "UInt64", "1", celtolean.PathUInt64, types.Uint(1).Divide(types.Uint(0)).Equal(types.Uint(0))},
		{"constant_error_absorbed", "1 / 0 == 0 || true", "Int64", "1", celtolean.PathInt64, types.True},
		{"int_conversion_invalid", "int(this) == 0", "String", `"invalid"`, 0, types.String("invalid").ConvertToType(types.IntType).Equal(types.Int(0))},
		{"int_conversion_valid", "int(this) == 42", "String", `"42"`, 0, types.String("42").ConvertToType(types.IntType).Equal(types.Int(42))},
		{"int_conversion_plus", "int(this) == 42", "String", `"+42"`, 0, types.String("+42").ConvertToType(types.IntType).Equal(types.Int(42))},
		{"int_conversion_min", "int(this) == -9223372036854775808", "String", `"-9223372036854775808"`, 0, types.String("-9223372036854775808").ConvertToType(types.IntType).Equal(types.Int(math.MinInt64))},
		{"int_conversion_overflow", "int(this) == -9223372036854775808", "String", `"9223372036854775808"`, 0, types.String("9223372036854775808").ConvertToType(types.IntType).Equal(types.Int(math.MinInt64))},
		{"int_conversion_uint_overflow", "int(this) == -1", "UInt64", "18446744073709551615", celtolean.PathUInt64, types.Uint(math.MaxUint64).ConvertToType(types.IntType).Equal(types.Int(-1))},
		{"float_nan_reflexivity", "this == this", "Float", "(0.0 / 0.0)", celtolean.PathDouble, types.Double(math.NaN()).Equal(types.Double(math.NaN()))},
		{"float_nan_inequality", "this != this", "Float", "(0.0 / 0.0)", celtolean.PathDouble, types.True},
		{"float_signed_zero", "this == 0.0", "Float", "(-0.0)", celtolean.PathDouble, types.Double(math.Copysign(0, -1)).Equal(types.Double(0))},
		{"float32_nan", "this == this", "Float32", "(0.0 / 0.0)", celtolean.PathFloat, types.Double(math.NaN()).Equal(types.Double(math.NaN()))},
		{"unique_nan", "this.unique()", "Array Float", "#[(0.0 / 0.0), (0.0 / 0.0)]", 0, types.True},
		{"unique_float_signed_zero", "this.unique()", "Array Float", "#[-0.0, 0.0]", 0, types.False},
		{"unique_float_repeated", "this.unique()", "Array Float", "#[1.5, 1.5]", 0, types.False},
		{"unique_float_distinct", "this.unique()", "Array Float", "#[1.5, 2.0]", 0, types.True},
		evaluated("membership_nan", "this in [this]", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("membership_nan_array", "0.0 in this", "Array Float", "#[(0.0 / 0.0)]", 0, []float64{math.NaN()}),
		evaluated("membership_signed_zero", "0.0 in this", "Array Float", "#[-0.0]", 0, []float64{math.Copysign(0, -1)}),
		evaluated("membership_mixed_unsigned", "1u in this", "Array Int64", "#[-1, 1]", 0, []int64{-1, 1}),
		evaluated("membership_uint_not_wrapped", "18446744073709551615u in this", "Array Int64", "#[-1]", 0, []int64{-1}),
		evaluated("membership_int32_not_wrapped", "2147483648 in this", "Array Int32", "#[-2147483648]", 0, []int64{math.MinInt32}),
		evaluated("membership_uint32", "this in [1, 2]", "UInt32", "2", celtolean.PathUInt32, uint64(2)),
		evaluated("membership_enum_alias", "1 in this", "Array EnumValue", "#[.unknown 1, .known]", 0, []int64{1, 1}),
		evaluated("nan_negated_less", "!(this < 1.0)", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("nan_negated_self_order", "!(this <= this)", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("nan_order_absorbed", "(this < 0.0) || true", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("nan_all_error", "!this.all(v, v < 1.0)", "Array Float", "#[(0.0 / 0.0)]", 0, []float64{math.NaN()}),
		evaluated("nan_all_false_absorbs", "!this.all(v, v < 1.0)", "Array Float", "#[(0.0 / 0.0), 2.0]", 0, []float64{math.NaN(), 2}),
		evaluated("mixed_double_int_equality", "this == 9007199254740993", "Float", "9007199254740992.0", celtolean.PathDouble, float64(9007199254740992)),
		evaluated("mixed_double_int_order", "this < 9007199254740993", "Float", "9007199254740992.0", celtolean.PathDouble, float64(9007199254740992)),
		evaluated("mixed_int_double_equality", "this == 9007199254740992.0", "Int64", "9007199254740993", celtolean.PathInt64, int64(9007199254740993)),
		evaluated("mixed_int_double_order", "this > 9007199254740992.0", "Int64", "9007199254740993", celtolean.PathInt64, int64(9007199254740993)),
		evaluated("mixed_double_uint_equality", "this == 18446744073709551615u", "Float", "18446744073709551616.0", celtolean.PathDouble, float64(18446744073709551616.0)),
		evaluated("mixed_double_uint_order", "this > 18446744073709551615u", "Float", "18446744073709551616.0", celtolean.PathDouble, float64(18446744073709551616.0)),
		evaluated("mixed_negative_signed_unsigned", "this < 0u", "Int64", "(-1)", celtolean.PathInt64, int64(-1)),
		evaluated("mixed_nan_order_error", "!(this < 1)", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("mixed_nan_order_absorbed", "this < 1 || true", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		{"int_conversion_nan", "int(this) == 0", "Float", "(0.0 / 0.0)", celtolean.PathDouble, types.Double(math.NaN()).ConvertToType(types.IntType).Equal(types.Int(0))},
		{"int_conversion_float32", "int(this) == 3", "Float32", "3.5", celtolean.PathFloat, types.Double(3.5).ConvertToType(types.IntType).Equal(types.Int(3))},
		evaluated("not_and_absorbed", "!(this / 0 == 0 && false)", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("not_and_absorbed_left", "!(false && this / 0 == 0)", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("not_or_absorbed", "!(this / 0 == 0 || true)", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("or_equality_absorbed", "(this / 0 == 0 || true) == true", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("and_equality_absorbed", "(this / 0 == 0 && false) == false", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("or_equality_error", "(this / 0 == 0 || false) == false", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("condition_absorbed", "(this / 0 == 0 || true) ? true : false", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("condition_error", "(this / 0 == 0) ? true : true", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("nested_condition_absorbed", "((this / 0 == 0 || true) ? this == 1 : false) == true", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("conditional_skip_false_term", "(true ? this : this / 0) == this", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("conditional_skip_true_term", "(false ? this / 0 : this) == this", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("all_error_absorbed", "!this.all(v, 1 / v > 0)", "Array Int64", "#[0, -1]", 0, []int64{0, -1}),
		evaluated("exists_error_absorbed", "this.exists(v, 1 / v > 0)", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
		evaluated("exists_unabsorbed_error", "!this.exists(v, 1 / v > 0)", "Array Int64", "#[0, -1]", 0, []int64{0, -1}),
		evaluated("all_false_predicate_absorbs", "!this.all(v, (v / 0 == 0) && false)", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("negated_all_dependent_index", "!this.all(v, this[0] < v)", "Array Int64", "#[1, 2]", 0, []int64{1, 2}),
		evaluated("all_empty_skips_index", "this.all(v, this[0] < v)", "Array Int64", "#[]", 0, []int64{}),
		evaluated("filter_predicate_absorbed", "this.filter(v, (1 / v > 0) || true).size() == this.size()", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
		evaluated("count_predicate_absorbed", "this.exists_one(v, (1 / v > 0) || true)", "Array Int64", "#[0]", 0, []int64{0}),
		evaluated("bool_conversion_invalid", "bool(this) == false", "String", `"invalid"`, 0, "invalid"),
		evaluated("bool_conversion_capital_t", "bool(this)", "String", `"T"`, 0, "T"),
		evaluated("bool_conversion_capital_f", "!bool(this)", "String", `"F"`, 0, "F"),
		evaluated("bool_conversion_empty", "!bool(this)", "String", `""`, 0, ""),
		evaluated("bool_conversion_predicate", "bool((this / 0 == 0) || true)", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("uint_conversion_negative", "uint(this) == 18446744073709551615u", "Int64", "(-1)", celtolean.PathInt64, int64(-1)),
		evaluated("uint_conversion_nan", "uint(this) == 0u", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("uint_conversion_negative_fraction", "uint(this) == 0u", "Float", "(-0.5)", celtolean.PathDouble, -0.5),
		evaluated("uint_conversion_valid", "uint(this) == 42u", "String", `"42"`, 0, "42"),
		evaluated("uint_conversion_plus", "uint(this) == 42u", "String", `"+42"`, 0, "+42"),
		evaluated("uint_conversion_string_overflow", "uint(this) == 0u", "String", `"18446744073709551616"`, 0, "18446744073709551616"),
		evaluated("int_conversion_min_double", "int(this) == -9223372036854775808", "Float", "(-9223372036854775808.0)", celtolean.PathDouble, float64(math.MinInt64)),
		evaluated("size_negative_difference", "this.size() - 1 == -1", "String", `""`, 0, ""),
		evaluated("size_negative_negation", "-this.size() == -1", "String", `"x"`, 0, "x"),
		evaluated("size_difference_not_zero", "this.size() - 1 == 0", "String", `""`, 0, ""),
		evaluated("filtered_map_skips_error", "this.map(v, v != 0, 1 / v).size() == 1", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
		evaluated("filtered_map_selected_error", "this.map(v, v == 0, 1 / v).size() == 1", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
		evaluated("computed_negative_index", "this[this.size() - 2] == 1", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("computed_last_index", "this[this.size() - 1] == 1", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("string_float_fraction", `string(this) == "1.5"`, "Float", "1.5", celtolean.PathDouble, 1.5),
		evaluated("string_float_integral", `string(this) == "1"`, "Float", "1.0", celtolean.PathDouble, 1.0),
		evaluated("string_float_small", `string(this) == "1e-07"`, "Float", "(Float.ofBits 4502148214488346440)", celtolean.PathDouble, 1e-7),
		evaluated("string_float_nan", `string(this) == "NaN"`, "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("string_float_negative_zero", `string(this) == "-0"`, "Float", "(Float.ofBits 9223372036854775808)", celtolean.PathDouble, math.Copysign(0, -1)),
		evaluated("string_bytes_utf8", `string(this) == "hello"`, "ByteArray", `("hello".toUTF8)`, 0, []byte("hello")),
		evaluated("string_bytes_invalid_utf8", `string(this) == ""`, "ByteArray", "(ByteArray.mk #[255])", 0, []byte{255}),
		evaluated("string_bytes_error_absorbed", `string(this) == "" || true`, "ByteArray", "(ByteArray.mk #[255])", 0, []byte{255}),
		evaluated("string_bool_predicate", `string(this > 0) == "true"`, "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("timestamp_invalid", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"invalid"`, 0, "invalid"),
		evaluated("timestamp_error_absorbed", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z") || true`, "String", `"invalid"`, 0, "invalid"),
		evaluated("timestamp_lowercase", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"1970-01-01t00:00:00z"`, 0, "1970-01-01t00:00:00z"),
		evaluated("timestamp_year_zero", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"0000-01-01T00:00:00Z"`, 0, "0000-01-01T00:00:00Z"),
		evaluated("timestamp_single_hour", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"1970-01-01T0:00:00Z"`, 0, "1970-01-01T0:00:00Z"),
		evaluated("timestamp_comma_fraction", `timestamp(this) > timestamp("1970-01-01T00:00:00Z")`, "String", `"1970-01-01T00:00:00,1Z"`, 0, "1970-01-01T00:00:00,1Z"),
		evaluated("timestamp_large_offset", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"1970-01-02T00:00:00+24:00"`, 0, "1970-01-02T00:00:00+24:00"),
		evaluated("timestamp_offset_minute", `timestamp(this) <= timestamp("1970-01-01T00:00:00Z")`, "String", `"1970-01-01T01:00:00+00:60"`, 0, "1970-01-01T01:00:00+00:60"),
		evaluated("duration_invalid", `duration(this) <= duration("0s")`, "String", `"invalid"`, 0, "invalid"),
		evaluated("duration_error_absorbed", `duration(this) <= duration("0s") || true`, "String", `"invalid"`, 0, "invalid"),
		evaluated("duration_zero", `duration(this) <= duration("0s")`, "String", `"0"`, 0, "0"),
		evaluated("duration_negative_zero", `duration(this) <= duration("0s")`, "String", `"-0"`, 0, "-0"),
		evaluated("duration_fraction_no_integer", `duration(this) > duration("0s")`, "String", `".5s"`, 0, ".5s"),
		evaluated("duration_fraction_no_digits", `duration(this) > duration("0s")`, "String", `"1.s"`, 0, "1.s"),
		evaluated("duration_fraction_empty", `duration(this) <= duration("0s")`, "String", `".s"`, 0, ".s"),
		evaluated("duration_greek_micro", `duration(this) > duration("0s")`, "String", `"1μs"`, 0, "1μs"),
		evaluated("duration_positive_overflow", `duration(this) > duration("0s")`, "String", `"9223372036854775808ns"`, 0, "9223372036854775808ns"),
		evaluated("duration_negative_min", `duration(this) < duration("0s")`, "String", `"-9223372036854775808ns"`, 0, "-9223372036854775808ns"),
		evaluated("timestamp_add_overflow", `this + duration("1s") > this`, "Cel.Timestamp", "(Cel.Timestamp.mk 253402300799 0)", 0, time.Unix(253402300799, 0).UTC()),
		evaluated("timestamp_sub_duration_overflow", `this - timestamp("0001-01-01T00:00:00Z") > duration("0s")`, "Cel.Timestamp", "(Cel.Timestamp.mk 253402300799 0)", 0, time.Unix(253402300799, 0).UTC()),
		evaluated("duration_add_overflow", `this + duration("1ns") > this`, "Cel.Duration", "(Cel.Duration.mk 9223372036 854775807)", 0, time.Duration(math.MaxInt64)),
		evaluated("duration_negate_overflow", `-this > duration("0s")`, "Cel.Duration", "(Cel.Duration.mk (-9223372036) (-854775808))", 0, time.Duration(math.MinInt64)),
	}
	fmt.Println("import Std\nimport Protovalidate.Cel\n\nset_option linter.unusedVariables false\n\nnamespace SemanticCorpus")
	fmt.Println("inductive EnumValue where\n  | known\n  | unknown (value : Int32)\n  deriving BEq\ndef EnumValue.toInt32 : EnumValue → Int32\n  | .known => 1\n  | .unknown value => value\n")
	for _, s := range samples {
		opts := celtolean.Options{}
		if s.domain != 0 {
			opts.PathAttrs = map[string]celtolean.PathAttr{"": s.domain}
		}
		for _, element := range []struct {
			carrier string
			attr    celtolean.PathAttr
		}{{"Array Float", celtolean.PathDouble}, {"Array Int64", celtolean.PathInt64},
			{"Array Int32", celtolean.PathInt32}, {"Array EnumValue", celtolean.PathEnumInt}} {
			if s.leanType == element.carrier {
				if opts.PathAttrs == nil {
					opts.PathAttrs = map[string]celtolean.PathAttr{}
				}
				opts.PathAttrs[celtolean.IterElem("")] = element.attr
				opts.PathAttrs[celtolean.IndexElem("")] = element.attr
			}
		}
		got, err := celtolean.Translate(s.expression, opts)
		if err != nil {
			fmt.Fprintln(os.Stderr, s.name, err)
			os.Exit(1)
		}
		fmt.Printf("def %s (x : %s) : Bool := decide (%s)\n", s.name, s.leanType, got.Lean)
	}
	decimalBits := []uint64{0, 1, 2, 1<<52 - 1, 1 << 52, 1<<52 + 1, 1 << 63, 1<<63 + 1,
		0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001}
	for _, value := range []float64{1e-7, 1e-6, 1e-5, 1e-4, 1e5, 1e6, 1e7, 1.0, 1.5, math.Pi, math.MaxFloat64} {
		bits := math.Float64bits(value)
		decimalBits = append(decimalBits, bits-1, bits, bits+1)
	}
	state := uint64(0x9e3779b97f4a7c15)
	for range 512 {
		state = state*6364136223846793005 + 1442695040888963407
		decimalBits = append(decimalBits, state)
	}
	for start := 0; start < len(decimalBits); start += 64 {
		fmt.Printf("\ndef decimalCases%d : Array (UInt64 × String) := #[\n", start/64)
		for i := start; i < start+64 && i < len(decimalBits); i++ {
			if i > start {
				fmt.Println(",")
			}
			bits := decimalBits[i]
			value := types.Double(math.Float64frombits(bits)).ConvertToType(types.StringType).Value().(string)
			fmt.Printf("  (%d, %s)", bits, celtolean.LeanString(value))
		}
		fmt.Println("\n]")
	}
	integerMagnitudes := []uint64{0, 1, 2, 1<<52 - 1, 1 << 52, 1<<52 + 1,
		1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<53 + 2, 1<<53 + 3,
		1<<63 - 1, 1 << 63, 1<<63 + 1, math.MaxUint64}
	for range 512 {
		state = state*6364136223846793005 + 1442695040888963407
		integerMagnitudes = append(integerMagnitudes, state)
	}
	for start := 0; start < len(integerMagnitudes); start += 64 {
		fmt.Printf("\ndef integerCases%d : Array (UInt64 × UInt64) := #[\n", start/64)
		for i := start; i < start+64 && i < len(integerMagnitudes); i++ {
			if i > start {
				fmt.Println(",")
			}
			magnitude := integerMagnitudes[i]
			fmt.Printf("  (%d, %d)", magnitude, math.Float64bits(float64(magnitude)))
		}
		fmt.Println("\n]")
	}
	fmt.Println("\nend SemanticCorpus\n\ndef main : IO Unit := do")
	for _, s := range samples {
		fmt.Printf("  unless SemanticCorpus.%s %s == %t do\n    throw (IO.userError %s)\n", s.name, s.leanValue, s.want == types.True, celtolean.LeanString(s.name))
	}
	for start := 0; start < len(decimalBits); start += 64 {
		fmt.Printf("  for (bits, expected) in SemanticCorpus.decimalCases%d do\n", start/64)
		fmt.Println("    let actual := Cel.toString (Float.ofBits bits)")
		fmt.Println("    unless actual == expected do")
		fmt.Println(`      throw (IO.userError s!"decimal {bits}: expected {expected}, got {actual}")`)
	}
	for start := 0; start < len(integerMagnitudes); start += 64 {
		fmt.Printf("  for (magnitude, expected) in SemanticCorpus.integerCases%d do\n", start/64)
		fmt.Println("    let actual := Cel.Numeric.integerBits false magnitude.toNat")
		fmt.Println("    unless actual == expected && actual == magnitude.toFloat.toBits do")
		fmt.Println(`      throw (IO.userError s!"integer conversion {magnitude}: expected {expected}, got {actual}")`)
		fmt.Println("    if magnitude != 0 then")
		fmt.Println("      unless Cel.Numeric.integerBits true magnitude.toNat == (expected ^^^ 9223372036854775808) do")
		fmt.Println(`        throw (IO.userError s!"negative integer conversion {magnitude}")`)
	}
}
