// semanticcorpus emits executable checks of actual translations against the
// pinned CEL scalar operators. The cases exercise runtime values, including
// errors; the generated predicates are evaluated by Lean's compiled runtime.
package main

import (
	"fmt"
	"math"
	"os"
	"regexp"
	"strings"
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

func (s sample) emit(opts celtolean.Options) {
	got, err := celtolean.Translate(s.expression, opts)
	if err != nil {
		fmt.Fprintln(os.Stderr, s.name, err)
		os.Exit(1)
	}
	fmt.Printf("def %s (%s : %s) : Bool := decide (%s)\n", s.name, got.Var, s.leanType, got.Lean)
}

// Compare compilation itself, including rejected patterns that cannot go
// through the literal gate. Both acceptance and labels come directly from
// Go regexp, independently of the generator's parser and probe walk.
func emitRegexCases() {
	nested := func(n int, body string) string {
		return strings.Repeat("(", n) + body + strings.Repeat(")", n)
	}
	fixed := strings.Repeat(".{2}", 8)
	repeatedDots := func(n int) string {
		return "(?:(?:" + strings.Repeat(".", n) + "){500}){2}"
	}
	largeBranch := "h(" + strings.Repeat(".{512}", 13) + ")"
	// A single literal is charged on input, at concat and alternate,
	// and three more times per non-capturing parenthesis pair.
	grouped := func(body string) string {
		return strings.Repeat("(?:", 1000) + body + strings.Repeat(")", 1000)
	}
	long := strings.Repeat("a", 11200)
	// The repeat prevents the final concat from re-pushing a literal.
	// 3001 * 11181 + 251 = 33554432, exactly maxRunes.
	atLimit := grouped(strings.Repeat("a", 11181)) + "{0}" + strings.Repeat("b", 251)
	var sparse []string
	for i := range 5600 {
		sparse = append(sparse, string(rune(0x4e00+2*i)))
	}
	patterns := []string{
		grouped(long), grouped(strings.Repeat("é", 11173)), grouped(strings.Repeat("é", 11174)),
		atLimit, atLimit + "b",
		// Captures, quantifiers and multi-rune alternatives have no root
		// rune slice. A later {0} cannot undo charges already incurred.
		grouped("(" + long + ")"), grouped(long + "+"), grouped(long + "|b"), grouped(long) + "{0}",
		grouped("[" + strings.Join(sparse, "") + "]"), grouped(strings.Join(sparse, "|")),
		// Flags remain outside the Lean grammar. Go rejects this one for size.
		strings.Repeat("(?i:", 1000) + long + strings.Repeat(")", 1000),
		nested(999, "a"), nested(1000, "a"),
		nested(999, "a|b"), nested(999, "abc"),
		nested(998, "a+"), nested(999, "a+"),
		nested(998, "a|bc"), nested(999, "a|bc"),
		nested(996, "ab|a"), nested(998, "ab|a"),
		nested(998, "a(?:)"), nested(999, "a(?:)"),
		nested(998, "^a$"), nested(999, "^a$"),
		// Go merges single-rune alternatives before flattening a nested
		// alternation. The identical classes then factor into a concat.
		nested(994, "a|b|(?:a|b|zz)"),
		nested(998, "a|b|(?:a|b|zz)"),
		nested(998, "(?:zz|a|b)|a|b"),
		nested(998, "[ab]|(?:(?:a|b)|zz)"),
		nested(998, "a|b|(?:a|b|(?:a|b|zz))"),
		nested(985, ".....x|.....y"),
		// Go factors each common dot or fixed repeat into a separate concat.
		// Each of the following four patterns reaches height 1001.
		nested(995, ".....x|.....y"),
		nested(990, "..........x|..........y"),
		nested(987, "..........x|..........y|.....z|.z|z"),
		nested(991, fixed+"x|"+fixed+"y"),
		repeatedDots(3356), // 3,356,000 instructions, above Go's 3,355,443 limit
		// Go checks subexpressions before an outer {0}. Exercise both
		// sides of the exact boundary without running a 3M-instruction VM.
		"(?:" + repeatedDots(3355) + "a{443}){0}",
		"(?:" + repeatedDots(3355) + "a{444}){0}",
		// Go 1.25.5 can retain a large cached size when factoring a new
		// alternative, or replacing a literal group with a singleton class.
		"(?:" + strings.Repeat(largeBranch+"|", 3) + largeBranch + ")(?:ab|ac){512}",
		"(?:x{512}x{512}x{512}){0}a(?:" + strings.Repeat("q", 6554) + ")[a]{512}",
		"^(foo|bar|cat|dog|rat|bat|hat){2}$",
		strings.Repeat("(?:foo|bar){2}", 5),
		"^x{4}(?:AA|AB|AC|AD|AE|AF|AG|AH|AI|AJ|AK){2}$",
		strings.Repeat("(?:", 1000) + "a" + strings.Repeat(")", 1000),
		"^(foo|)(^bar|baz)$", "^(cat|x{02}|dog)$", "a{3,2}", "(a{50}){21}",
		"[Aa]{2", "B.|[aA]{2", "[Aa].|[Aa]x", "[Δδ]", "[aA-Z]|zz",
		`^([^\x00-\x{d7ff}\x{e000}-\x{10ffff}](a|b){4}|x)$`,
		"^.*$", `^[^\d]+$`, `^\x{1F600}$`, `[\w\s]+`, `\x00`,
	}
	inputs := []string{"", "a", "b", "abc", "aa", "foo", "bar", "foobaz", "x{02}", "xx", "dog", "9", "😀", "a\nb", "\x00", "aaaaax", "a{2", "A{2", "δ", "x"}
	var literals []string
	for _, input := range inputs {
		literals = append(literals, celtolean.LeanString(input))
	}
	fmt.Println("def checkRegexes : IO Unit := do")
	// Go 1.25.5 drops the fold on the second branch. Check its exact
	// answer as well as the two independent subset rejections.
	const mixed, input = "A.|[Aa]{2", "a{2"
	if celtolean.RegexAccepted(mixed) == nil {
		panic("accepted mixed case folding: " + mixed)
	}
	fmt.Printf(`  let mixed := %s
  unless !Cel.Regex.accepts mixed && Cel.regexMatch %s mixed == %t do
    throw (IO.userError "mixed case folding mismatch")
`, celtolean.LeanString(mixed), celtolean.LeanString(input), regexp.MustCompile(mixed).MatchString(input))
	fmt.Printf("  let inputs := #[%s]\n", strings.Join(literals, ", "))
	fmt.Println("  let cases : Array (String × Option (Array Bool)) := #[")
	for i, pattern := range patterns {
		if i > 0 {
			fmt.Println(",")
		}
		re, err := regexp.Compile(pattern)
		if (celtolean.RegexAccepted(pattern) == nil) != (err == nil) {
			panic("regex gate disagrees with regexp.Compile for " + pattern)
		}
		if err != nil {
			fmt.Printf("    (%s, none)", celtolean.LeanString(pattern))
			continue
		}
		var labels []string
		for _, input := range inputs {
			labels = append(labels, fmt.Sprint(re.MatchString(input)))
		}
		fmt.Printf("    (%s, some #[%s])", celtolean.LeanString(pattern), strings.Join(labels, ", "))
	}
	fmt.Print(`
  ]
  for (pattern, expected) in cases do
    let actual := (Cel.Regex.compile pattern).toOption.map fun (prog, entry) =>
      inputs.map (Cel.Regex.search prog entry)
    unless actual == expected && Cel.Regex.accepts pattern == expected.isSome do
      throw (IO.userError s!"regex mismatch for {pattern}: expected {expected}, got {actual}")

`)
}

func main() {
	innerRows := func(qty uint32) map[string]any {
		return map[string]any{"tag": "t", "rows": []map[string]map[string]uint32{{"inner": {"qty": qty}}}}
	}
	intResult := func(a, b int64, modulo bool) ref.Val {
		if modulo {
			return types.Int(a).Modulo(types.Int(b))
		}
		return types.Int(a).Divide(types.Int(b))
	}
	// A long whole part exercises Go's two different decimal point counters.
	longWhole := "1" + strings.Repeat("0", 1000)
	samples := []sample{
		evaluated("subtraction_not_natural", "1 - 2 == 0", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("subtraction_negative", "1 - 2 == -1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("literal_negative_division", "(1 - 8) / 2 == -3", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("literal_negative_remainder", "-(1 + 6) % 2 == -1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("literal_negative_product", "(1 - 2) * 2 == -2", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("double_negation", "-(-(1 - 2)) == -1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("concat_signed_subtraction", "([1] + [2]).exists(n, n - 2 == -1)", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("false_binder", "[true].all(False, false && False)", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("list_literal_subtraction", "[1][0] - 2 == -1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("map_literal_subtraction", "[1].map(n, n - 2).exists(n, n == 0)", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("conditional_signed", "(true ? 2147483648 : this) > this", "Int32", "0", celtolean.PathInt32, int64(0)),
		evaluated("conditional_unsigned", "(false ? this : 4294967296u) > this", "UInt32", "0", celtolean.PathUInt32, uint64(0)),
		evaluated("conditional_signed_no_wrap", "this == (true ? 2147483648 : 0)", "Int32", "(-2147483648)", celtolean.PathInt32, int64(math.MinInt32)),
		evaluated("conditional_unsigned_no_wrap", "this == (false ? 1u : 4294967296u)", "UInt32", "0", celtolean.PathUInt32, uint64(0)),
		evaluated("conditional_negative", "(true ? -1 : 0) < 0", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("conditional_float", "(false ? this : 1.1) < this", "Float32", "1.1", celtolean.PathFloat, float32(1.1)),
		evaluated("list_boolean_error", "[!(1u / this == 1u)].size() == 1", "UInt64", "0", celtolean.PathUInt64, uint64(0)),
		evaluated("list_boolean_false", "[!(1u / this == 1u)].size() == 1", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
		evaluated("list_boolean_absorbed", "[(1u / this == 1u) || true].size() == 1", "UInt64", "0", celtolean.PathUInt64, uint64(0)),
		evaluated("map_value_error", "{'key': !(1 / this == 1)}.size() == 1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("map_key_error", "{!(1 / this == 1): 1}.size() == 1", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("map_boolean_error", "this.map(n, !(1 / n == 1)).size() == 1", "Array Int64", "#[0]", 0, []int64{0}),
		evaluated("map_boolean_false", "this.map(n, !(1 / n == 1)).size() == 1", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("map_filtered_boolean_error", "this.map(n, n == 0, !(1 / n == 1)).size() == 1", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
		evaluated("map_filtered_boolean_skip", "this.map(n, n != 0, !(1 / n == 1)).size() == 1", "Array Int64", "#[0, 1]", 0, []int64{0, 1}),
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
		evaluated("membership_subtraction", "this in [1 - 2]", "Int32", "(-1)", celtolean.PathInt32, int32(-1)),
		evaluated("membership_subtraction_not_zero", "this in [1 - 2]", "Int32", "0", celtolean.PathInt32, int32(0)),
		evaluated("membership_computed_key", "this in {1 - 2: true}", "Int32", "(-1)", celtolean.PathInt32, int32(-1)),
		evaluated("membership_float_precision", "this in [1.1]", "Float32", "1.1", celtolean.PathFloat, float32(1.1)),
		evaluated("array_unsigned_no_wrap", "this == [4294967296u]", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("array_signed_no_wrap", "this == [2147483648]", "Array Int32", "#[-2147483648]", 0, []int32{math.MinInt32}),
		evaluated("array_negative_no_wrap", "this == [-2147483649]", "Array Int32", "#[2147483647]", 0, []int32{math.MaxInt32}),
		evaluated("array_signed_boundaries", "[-2147483648, 2147483647] == this", "Array Int32", "#[-2147483648, 2147483647]", 0, []int32{math.MinInt32, math.MaxInt32}),
		evaluated("array_computed", "this == [1 - 2]", "Array Int32", "#[-1]", 0, []int32{-1}),
		evaluated("array_concat_no_wrap", "this + [4294967296u] != [0u, 0u]", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("array_conditional_no_wrap", "(true ? this : [0u]) == [4294967296u]", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("array_mixed", "this == [1]", "Array UInt32", "#[1]", 0, []uint32{1}),
		evaluated("array_mixed_sign", "this != [-1]", "Array UInt32", "#[4294967295]", 0, []uint32{math.MaxUint32}),
		evaluated("array_filter_exists", "this.filter(x, x > 0).exists(y, y + 1 > 0)", "Array Int32", "#[-1, 2147483647]", 0, []int32{-1, math.MaxInt32}),
		evaluated("nested_array_siblings", "[this, [4294967296u]][0][0] == 4294967296u", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("nested_mixed_equality", "[this] == [[1]]", "Array UInt32", "#[1]", 0, []uint32{1}),
		evaluated("nested_mixed_inequality", "[[this]] != [[[-1]]]", "Array UInt32", "#[4294967295]", 0, []uint32{math.MaxUint32}),
		evaluated("nested_float_nan", "[[this]] != [[this]]", "Array Float", "#[(0.0 / 0.0)]", 0, []float64{math.NaN()}),
		evaluated("nested_membership", "this in [this]", "Array Int32", "#[-1]", 0, []int32{-1}),
		evaluated("nested_membership_int32", "[1] in this", "Array (Array Int32)", "#[#[0], #[1]]", 0, [][]int32{{0}, {1}}),
		evaluated("nested_membership_uint32", "[1] in this", "Array (Array UInt32)", "#[#[1]]", 0, [][]uint32{{1}}),
		evaluated("nested_membership_string", "['x'] in this", "Array (Array String)", `#[#["x"]]`, 0, [][]string{{"x"}}),
		evaluated("nested_mixed_membership", "[[1u]] in [[this]]", "Array Int32", "#[1]", 0, []int32{1}),
		evaluated("nested_map_equality", "{'k': [this]} == {'k': [[1]]}", "Array UInt32", "#[1]", 0, []uint32{1}),
		evaluated("nested_map_membership", "this in [{'k': [1]}]", "Std.HashMap String (Array UInt32)", `(Std.HashMap.ofList [("k", #[1])])`, 0, map[string][]uint32{"k": {1}}),
		evaluated("map_mixed_keys", "this == {0: 'foo'}", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_mixed_keys_no_wrap", "this == {-1: 'foo'}", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(4294967295, "foo")])`, 0, map[uint32]string{math.MaxUint32: "foo"}),
		evaluated("nested_literal_select", "{'xs': this}.xs[0] == 4294967296u", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("nested_array_choice", "(true ? this : [4294967296u])[0] == 0u", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("array_string_choice", "(true ? this : ['x'])[0] == 'x'", "Array String", `#["y"]`, 0, []string{"y"}),
		evaluated("nested_list_choice", "(true ? this : [4294967296u])[0] == 0u", "List UInt32", "[0]", 0, []uint32{0}),
		evaluated("nested_list_array", "this == [[1u]]", "List (Array Int32)", "[#[1]]", 0, [][]int32{{1}}),
		evaluated("nested_map_choice", "(true ? this : {'k': 0u})['k'] == 0u", "Std.HashMap String UInt32", `(Std.HashMap.ofList [("k", 0)])`, 0, map[string]uint32{"k": 0}),
		evaluated("computed_key_choice", "(this.size() > 0 ? this : {1u: 'bar'})[dyn(this.size())] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(1, "foo")])`, 0, map[uint32]string{1: "foo"}),
		evaluated("nested_key_choice", "(true ? this : {0u: 'x'})[0u] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("nested_map_array_choice", "(false ? this : {'k': [4294967296u]})['k'][0] == 4294967296u", "Std.HashMap String (Array UInt32)", `(Std.HashMap.ofList [("k", #[0])])`, 0, map[string][]uint32{"k": {0}}),
		evaluated("rows_uint32", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 4294967296u", "Batch UInt32", `⟨"t", #[⟨0, none⟩]⟩`, celtolean.PathUInt32, map[string]any{"tag": "t", "rows": []map[string]uint32{{"count": 0}}}),
		evaluated("rows_int32", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 2147483648", "Batch Int32", `⟨"t", #[⟨-2147483648, none⟩]⟩`, celtolean.PathInt32, map[string]any{"tag": "t", "rows": []map[string]int32{{"count": math.MinInt32}}}),
		evaluated("rows_int32_zero", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 4294967296", "Batch Int32", `⟨"t", #[⟨0, none⟩]⟩`, celtolean.PathInt32, map[string]any{"tag": "t", "rows": []map[string]int32{{"count": 0}}}),
		evaluated("rows_present", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 0u", "Batch UInt32", `⟨"t", #[⟨0, none⟩]⟩`, celtolean.PathUInt32, map[string]any{"tag": "t", "rows": []map[string]uint32{{"count": 0}}}),
		evaluated("rows_inner_no_wrap", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].inner.qty == 4294967296u", "Batch UInt32", `⟨"t", #[⟨0, some ⟨0⟩⟩]⟩`, celtolean.PathUInt32, innerRows(0)),
		evaluated("rows_inner_present", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].inner.qty == 7u", "Batch UInt32", `⟨"t", #[⟨0, some ⟨7⟩⟩]⟩`, celtolean.PathUInt32, innerRows(7)),
		// An absent protobuf message exposes the default instance when traversed.
		evaluated("rows_inner_default", "(false ? {this.tag: []} : {'k': this.rows})['k'][0].inner.qty == 0u", "Batch UInt32", `⟨"t", #[⟨0, none⟩]⟩`, celtolean.PathUInt32, innerRows(0)),
		evaluated("nested_uint32", "[this][0][0] == 4294967296u", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("nested_int32_high", "[this][0][0] == 2147483648", "Array Int32", "#[-2147483648]", 0, []int32{math.MinInt32}),
		evaluated("nested_int32_low", "[this][0][0] == -2147483649", "Array Int32", "#[2147483647]", 0, []int32{math.MaxInt32}),
		evaluated("nested_map", "{'outer': this}['outer']['inner'] == 4294967296u", "Std.HashMap String UInt32", `(Std.HashMap.ofList [("inner", 0)])`, 0, map[string]uint32{"inner": 0}),
		evaluated("nested_map_select", "{'outer': this}['outer'].inner == 4294967296u", "Std.HashMap String UInt32", `(Std.HashMap.ofList [("inner", 0)])`, 0, map[string]uint32{"inner": 0}),
		evaluated("nested_map_has", "has([this][0].inner)", "Std.HashMap String UInt32", `(Std.HashMap.ofList [("inner", 0)])`, 0, map[string]uint32{"inner": 0}),
		evaluated("nested_map_absent", "!has([this][0].inner)", "Std.HashMap String UInt32", `(Std.HashMap.ofList [])`, 0, map[string]uint32{}),
		evaluated("nested_map_literal", "{'a': {'b': this}}['a']['b'][0] == 2147483648", "Array Int32", "#[-2147483648]", 0, []int32{math.MinInt32}),
		evaluated("nested_carrier", "this[0][0u][0] + 1 == 2147483648", "Array (Std.HashMap UInt32 (Array Int32))", `#[Std.HashMap.ofList [(0, #[2147483647])]]`, 0, []map[uint32][]int32{{0: {math.MaxInt32}}}),
		evaluated("nested_exists", "[this].exists(row, row.exists(n, n == 4294967296u))", "Array UInt32", "#[0]", 0, []uint32{0}),
		evaluated("nested_map_filter", "[this].map(row, row).filter(row, true)[0][0] == -2147483649", "Array Int32", "#[2147483647]", 0, []int32{math.MaxInt32}),
		evaluated("nested_index_valid", "[[this]][0][0][0] == 4294967295u", "Array UInt32", "#[4294967295]", 0, []uint32{math.MaxUint32}),
		evaluated("map_uint32_key", "this[0u] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_uint32_key_overflow", "this[4294967296u] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_uint32_dynamic_overflow", "this[uint(this.size()) + 4294967295u] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_uint32_missing_negated", "!(this[4294967296u] == 'bar')", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_int32_key_underflow", "this[-2147483649] == 'foo'", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(2147483647, "foo")])`, 0, map[int32]string{math.MaxInt32: "foo"}),
		evaluated("map_int32_key_min", "this[-2147483648] == 'foo'", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(-2147483648, "foo")])`, 0, map[int32]string{math.MinInt32: "foo"}),
		// Store the key a wrapping conversion would have selected. An out-of-range
		// lookup is a CEL error even inside negation.
		evaluated("map_uint32_dyn_zero", "this[dyn(0)] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_uint32_dyn_negative", "this[dyn(-1)] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(4294967295, "foo")])`, 0, map[uint32]string{math.MaxUint32: "foo"}),
		evaluated("map_uint32_dyn_high", "this[dyn(4294967296)] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_uint32_dyn_negated", "!(this[dyn(4294967296)] == 'foo')", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_int32_dyn_zero", "this[dyn(0u)] == 'foo'", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[int32]string{0: "foo"}),
		evaluated("map_int32_dyn_high", "this[dyn(2147483648u)] == 'foo'", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(-2147483648, "foo")])`, 0, map[int32]string{math.MinInt32: "foo"}),
		evaluated("map_int32_dyn_negated", "!(this[dyn(2147483648u)] == 'foo')", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(-2147483648, "foo")])`, 0, map[int32]string{math.MinInt32: "foo"}),
		evaluated("map_uint64_dyn_max", "this[dyn(9223372036854775807)] == 'foo'", "Std.HashMap UInt64 String", `(Std.HashMap.ofList [(9223372036854775807, "foo")])`, 0, map[uint64]string{math.MaxInt64: "foo"}),
		evaluated("map_uint64_dyn_negative", "!(this[dyn(-1)] == 'bar')", "Std.HashMap UInt64 String", `(Std.HashMap.ofList [(18446744073709551615, "foo")])`, 0, map[uint64]string{math.MaxUint64: "foo"}),
		evaluated("map_int64_double_zero", "this[dyn(0.0)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[int64]string{0: "foo"}),
		evaluated("map_int64_double_negative", "this[dyn(-1.0)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(-1, "foo")])`, 0, map[int64]string{-1: "foo"}),
		evaluated("map_int64_double_fraction", "!(this[dyn(0.5)] == 'bar')", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[int64]string{0: "foo"}),
		evaluated("map_int64_double_no_round", "this[dyn(9007199254740992.0)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(9007199254740993, "foo")])`, 0, map[int64]string{9007199254740993: "foo"}),
		evaluated("map_int64_double_min", "this[dyn(-9223372036854775808.0)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(-9223372036854775808, "foo")])`, 0, map[int64]string{math.MinInt64: "foo"}),
		evaluated("map_uint64_double_large", "this[dyn(9223372036854775808.0)] == 'foo'", "Std.HashMap UInt64 String", `(Std.HashMap.ofList [(9223372036854775808, "foo")])`, 0, map[uint64]string{1 << 63: "foo"}),
		evaluated("map_int32_double_negative", "this[dyn(-2.0)] == 'foo'", "Std.HashMap Int32 String", `(Std.HashMap.ofList [(-2, "foo")])`, 0, map[int32]string{-2: "foo"}),
		evaluated("map_uint32_double_high", "this[dyn(4294967296.0)] == 'foo'", "Std.HashMap UInt32 String", `(Std.HashMap.ofList [(0, "foo")])`, 0, map[uint32]string{0: "foo"}),
		evaluated("map_int64_dyn_max", "this[dyn(9223372036854775807u)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(9223372036854775807, "foo")])`, 0, map[int64]string{math.MaxInt64: "foo"}),
		evaluated("map_int64_dyn_high", "this[dyn(9223372036854775808u)] == 'foo'", "Std.HashMap Int64 String", `(Std.HashMap.ofList [(-9223372036854775808, "foo")])`, 0, map[int64]string{math.MinInt64: "foo"}),
		evaluated("list_int32_index", "['foo'][this] == 'foo'", "Int32", "0", 0, int32(0)),
		evaluated("list_int32_negative_index", "['foo'][this] == 'foo'", "Int32", "(-1)", 0, int32(-1)),
		evaluated("list_int64_index", "['foo'][this] == 'foo'", "Int64", "0", 0, int64(0)),
		evaluated("array_float_signed_zero", "this == [0.0]", "Array Float32", "#[-0.0]", 0, []float32{float32(math.Copysign(0, -1))}),
		evaluated("array_float_nan", "this == this", "Array Float", "#[(0.0 / 0.0)]", 0, []float64{math.NaN()}),
		evaluated("array_float_precision", "this == [1.1]", "Array Float32", "#[1.1]", 0, []float32{1.1}),
		{"ip_conditional", "this.isIp(true ? 4 : 6)", "String", `"192.0.2.1"`, 0, types.True},
		{"ip_conversion", "this.isIp(int(4u))", "String", `"192.0.2.1"`, 0, types.True},
		{"ip_prefix_collection_bool", "this.isIpPrefix([1 == 1][0])", "String", `"192.168.1.1/24"`, 0, types.False},
		{"ip_prefix_boolean_error", "this.isIpPrefix(2+2, !(1/0 == 0))", "String", `"192.168.1.1/24"`, 0, intResult(1, 0, false)},
		{"ip_prefix_strict_error", "this.isIpPrefix(!(1/0 == 0))", "String", `"192.168.1.1/24"`, 0, intResult(1, 0, false)},
		{"host_and_port_error", "this.isHostAndPort(!(1/0 == 0))", "String", `"example.com"`, 0, intResult(1, 0, false)},
		{"host_and_port_error_negated", "!this.isHostAndPort(!(1/0 == 0))", "String", `"bad host"`, 0, intResult(1, 0, false)},
		{"host_and_port_error_absorbed", "this.isHostAndPort((1/0 == 0) || true)", "String", `"example.com:80"`, 0, types.True},
		{"ip_computed", "this.isIp(2 + 2)", "String", `"2001:db8::1"`, 0, types.False},
		{"ip_prefix_conditional", "this.isIpPrefix(true ? 4 : 6)", "String", `"192.0.2.0/24"`, 0, types.True},
		{"infinity_conditional", "this.isInf(true ? 1 : -1)", "Float", "(1.0 / 0.0)", celtolean.PathDouble, types.True},
		{"infinity_opposite_sign", "this.isInf(true ? 1 : -1)", "Float", "(-1.0 / 0.0)", celtolean.PathDouble, types.False},
		evaluated("membership_nan", "this in [this]", "Float", "(0.0 / 0.0)", celtolean.PathDouble, math.NaN()),
		evaluated("membership_nan_array", "0.0 in this", "Array Float", "#[(0.0 / 0.0)]", 0, []float64{math.NaN()}),
		evaluated("membership_signed_zero", "0.0 in this", "Array Float", "#[-0.0]", 0, []float64{math.Copysign(0, -1)}),
		evaluated("membership_mixed_unsigned", "1u in this", "Array Int64", "#[-1, 1]", 0, []int64{-1, 1}),
		evaluated("membership_uint_not_wrapped", "18446744073709551615u in this", "Array Int64", "#[-1]", 0, []int64{-1}),
		evaluated("membership_int32_not_wrapped", "2147483648 in this", "Array Int32", "#[-2147483648]", 0, []int64{math.MinInt32}),
		evaluated("membership_uint32", "this in [1, 2]", "UInt32", "2", celtolean.PathUInt32, uint64(2)),
		evaluated("membership_enum_alias", "1 in this", "Array EnumValue", "#[.unknown 1, .known]", celtolean.PathEnumInt, []int64{1, 1}),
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
		evaluated("bool_order_error", "(!(1 / 0 == 0)) < true", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_order_null_error", "dyn((!(1 / 0 == 0)) < true) != null", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_le_error", "false <= (!(1 / this == 0))", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_gt_error", "true > (!(1 / this == 0))", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_ge_error", "(!(1 / this == 0)) >= false", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_eq_error", "(!(1 / this == 0)) == false", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_ne_error", "true != (!(1 / this == 0))", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_eq_null_error", "dyn((!(1 / this == 0)) == false) != null", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_ne_null_error", "!(null == dyn(true != (!(1 / this == 0))))", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("bool_order_false_nonnull", "dyn((!(1 / this == 0)) < true) != null", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("bool_order_true", "(!(1 / this == 0)) < true", "Int64", "2", celtolean.PathInt64, int64(2)),
		evaluated("condition_absorbed", "(this / 0 == 0 || true) ? true : false", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("condition_error", "(this / 0 == 0) ? true : true", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("nested_condition_absorbed", "((this / 0 == 0 || true) ? this == 1 : false) == true", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("conditional_skip_false_term", "(true ? this : this / 0) == this", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("conditional_skip_true_term", "(false ? this / 0 : this) == this", "Int64", "1", celtolean.PathInt64, int64(1)),
		evaluated("null_message_ne", "(this.tag == '' ? dyn(null) : this) != null", "Batch UInt32", `⟨"t", #[]⟩`, celtolean.PathUInt32, map[string]any{"tag": "t"}),
		evaluated("null_message_eq", "null == (this.tag == '' ? dyn(null) : this)", "Batch UInt32", `⟨"", #[]⟩`, celtolean.PathUInt32, map[string]any{"tag": ""}),
		evaluated("null_missing_row", "(this.tag == '' ? dyn(null) : this.rows[0]) != null", "Batch UInt32", `⟨"t", #[]⟩`, celtolean.PathUInt32, map[string]any{"tag": "t", "rows": []any{}}),
		evaluated("null_double_valid", "(this == 0u ? dyn(null) : dyn(double('1.5'))) != null", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
		evaluated("null_predicate_error", "dyn(!(double('bad') == 0.0)) != null", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
		evaluated("null_absorbed_error", "dyn(double('bad') != 0.0 || true) != null", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
		evaluated("null_conditional_error", "dyn(this ? 1 / 0 : 42) != null", "Bool", "true", 0, true),
		evaluated("null_conditional_skip", "dyn(this ? 1 / 0 : 42) != null", "Bool", "false", 0, false),
		evaluated("null_conditional_negated", "!(null == dyn(this ? 1 / 0 : 42))", "Bool", "true", 0, true),
		evaluated("null_timestamp_error", "dyn(timestamp(this)) != null", "String", `"bad"`, 0, "bad"),
		evaluated("null_duration_error", "null != dyn(duration(this))", "String", `"bad"`, 0, "bad"),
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
		evaluated("dynamic_double_index", "this[dyn(0.0)] == 1", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("dynamic_uint_index", "this[dyn(1u)] == 2", "Array Int64", "#[1, 2]", 0, []int64{1, 2}),
		evaluated("list_dynamic_uint_index", "this[dyn(1u)] == 'ok'", "List String", `["", "ok"]`, 0, []string{"", "ok"}),
		evaluated("list_dynamic_double_index", "this[dyn(1.0)] == 'ok'", "List String", `["", "ok"]`, 0, []string{"", "ok"}),
		evaluated("dynamic_fractional_index", "!(this[dyn(0.5)] == 2)", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("dynamic_oversized_index", "this[dyn(9223372036854775808u)] == 1", "Array Int64", "#[1]", 0, []int64{1}),
		evaluated("bytes_order", "this > b'abc'", "ByteArray", "(ByteArray.mk #[0xff])", 0, []byte{255}),
		evaluated("bytes_identity", "bytes(this) == this", "ByteArray", "(ByteArray.mk #[0xff])", 0, []byte{255}),
		evaluated("dynamic_non_null", "dyn(this) != null", "Int64", "0", celtolean.PathInt64, int64(0)),
		evaluated("timestamp_equal_unknown", "this == timestamp('1970-01-01T00:00:00Z')", "Cel.Timestamp", "({ «Unknown.Fields» := Std.HashMap.ofList [(9, #[.VARINT 42])] } : Cel.Timestamp)", 0, time.Unix(0, 0).UTC()),
		evaluated("duration_equal_unknown", "this == duration('1s')", "Cel.Duration", "({ seconds := 1, «Unknown.Fields» := Std.HashMap.ofList [(9, #[.VARINT 42])] } : Cel.Duration)", 0, time.Second),
		evaluated("double_string_literal", `double('1.5') == 1.5`, "String", `""`, 0, ""),
		evaluated("double_string_decimal", `double(this) == 1.5`, "String", `"+1_5e-1"`, 0, "+1_5e-1"),
		evaluated("double_string_hex", `double(this) == 1.5`, "String", `"0X_1.8P0"`, 0, "0X_1.8P0"),
		evaluated("double_string_invalid", `double(this) == 0.0`, "String", `" 0"`, 0, " 0"),
		evaluated("double_string_infinite", `double(this) < 0.0`, "String", `"-Infinity"`, 0, "-Infinity"),
		evaluated("double_string_nan", `double(this) != 0.0`, "String", `"nAn"`, 0, "nAn"),
		evaluated("double_string_overflow", `double(this) >= 0.0`, "String", `"1e309"`, 0, "1e309"),
		evaluated("double_string_underflow", `double(this) == 0.0`, "String", `"1e-99999"`, 0, "1e-99999"),
		evaluated("double_string_long_fallback", `double(this) == 1e-201`, "String", celtolean.LeanString(longWhole+"e-1000"), 0, longWhole+"e-1000"),
		evaluated("double_string_long_fast", `double(this) == 1e18`, "String", celtolean.LeanString(longWhole+"e-982"), 0, longWhole+"e-982"),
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
		evaluated("duration_max", `duration(this) >= duration("9223372036854775807ns")`, "String", `"9223372036854775807ns"`, 0, "9223372036854775807ns"),
		evaluated("duration_max_truncated", `duration(this) >= duration("9223372036854775807ns")`, "String", `"9223372036854775807.4ns"`, 0, "9223372036854775807.4ns"),
		evaluated("duration_max_rounded_overflow", `duration(this) > duration("0s")`, "String", `"9223372036854775807.99999999999999999ns"`, 0, "9223372036854775807.99999999999999999ns"),
		evaluated("duration_positive_overflow", `duration(this) > duration("0s")`, "String", `"9223372036854775808ns"`, 0, "9223372036854775808ns"),
		evaluated("duration_negative_min", `duration(this) < duration("0s")`, "String", `"-9223372036854775808ns"`, 0, "-9223372036854775808ns"),
		evaluated("duration_min_rounded_overflow", `duration(this) < duration("0s")`, "String", `"-9223372036854775808.99999999999999999ns"`, 0, "-9223372036854775808.99999999999999999ns"),
		evaluated("duration_dynamic_overflow_null", `dyn(duration(dyn('9223372036854775807.99999999999999999ns'))) != null`, "String", `""`, 0, ""),
		evaluated("duration_fraction_order", `duration(this) <= duration("2ns")`, "String", `"0.00000000005000m"`, 0, "0.00000000005000m"),
		evaluated("duration_fraction_cutoff", `duration(this) < duration("16ms")`, "String", `"0.016000000000000000000024s"`, 0, "0.016000000000000000000024s"),
		evaluated("duration_uint64_sum", `duration(this) <= duration("0s")`, "String", `"9223372036854775808ns9223372036854775808ns"`, 0, "9223372036854775808ns9223372036854775808ns"),
		evaluated("timestamp_add_overflow", `this + duration("1s") > this`, "Cel.Timestamp", "(Cel.Timestamp.mk 253402300799 0)", 0, time.Unix(253402300799, 0).UTC()),
		evaluated("timestamp_sub_duration_overflow", `this - timestamp("0001-01-01T00:00:00Z") > duration("0s")`, "Cel.Timestamp", "(Cel.Timestamp.mk 253402300799 0)", 0, time.Unix(253402300799, 0).UTC()),
		evaluated("timestamp_sub_min_duration", `this - duration("-9223372036854775808ns") > this`, "Cel.Timestamp", "(Cel.Timestamp.mk 0 0)", 0, time.Unix(0, 0).UTC()),
		evaluated("timestamp_sub_negatable_duration", `this - duration("-9223372036854775807ns") > this`, "Cel.Timestamp", "(Cel.Timestamp.mk 0 0)", 0, time.Unix(0, 0).UTC()),
		// Both exact differences fit in int64, but the whole seconds overflow before adding the nanos.
		evaluated("timestamp_diff_seconds_overflow", `this - timestamp("1970-01-01T00:00:00.145224193Z") > duration("0s")`, "Cel.Timestamp", "(Cel.Timestamp.mk 9223372037 0)", 0, time.Unix(9223372037, 0).UTC()),
		evaluated("timestamp_diff_seconds_underflow", `this - timestamp("1970-01-01T00:00:00Z") < duration("0s")`, "Cel.Timestamp", "(Cel.Timestamp.mk (-9223372037) 145224192)", 0, time.Unix(-9223372037, 145224192).UTC()),
		evaluated("duration_add_overflow", `this + duration("1ns") > this`, "Cel.Duration", "(Cel.Duration.mk 9223372036 854775807)", 0, time.Duration(math.MaxInt64)),
		evaluated("duration_sub_overflow", `duration("0s") - this > duration("0s")`, "Cel.Duration", "(Cel.Duration.mk (-9223372036) (-854775808))", 0, time.Duration(math.MinInt64)),
		// Only the root message is classified. Lean must infer the map lookup.
		evaluated("sparse_uint_map", "this.labels[1u] == 'ok'", "SparseLabels",
			`{ labels := Std.HashMap.ofList [(1, "ok")] }`, celtolean.PathMessage, map[string]any{"labels": map[uint64]string{1: "ok"}}),
	}
	// An unselected error must not affect the null branch. Negating equality
	// distinguishes a selected CEL error from an ordinary false result.
	for _, tc := range []struct{ name, term string }{
		{"null_double", "double('bad')"},
		{"null_division", "1 / 0"},
		{"null_int", "int('bad')"},
	} {
		expr := "(this == 0u ? dyn(null) : dyn(" + tc.term + "))"
		samples = append(samples,
			evaluated(tc.name+"_ne_skip", expr+" != null", "UInt64", "0", celtolean.PathUInt64, uint64(0)),
			evaluated(tc.name+"_ne_error", expr+" != null", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
			evaluated(tc.name+"_eq_skip", expr+" == null", "UInt64", "0", celtolean.PathUInt64, uint64(0)),
			evaluated(tc.name+"_eq_error", expr+" == null", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
			evaluated(tc.name+"_negated_eq_error", "!("+expr+" == null)", "UInt64", "1", celtolean.PathUInt64, uint64(1)),
		)
	}
	fmt.Println("import Std\nimport Protovalidate.Cel\n\nset_option linter.unusedVariables false\n\nnamespace SemanticCorpus")
	fmt.Print("inductive EnumValue where\n  | known\n  | unknown (value : Int32)\n  deriving BEq\ndef EnumValue.toInt32 : EnumValue → Int32\n  | .known => 1\n  | .unknown value => value\n\n")
	fmt.Print(`structure Inner where
  qty : UInt32
  deriving Inhabited
structure Row (α : Type) where
  count : α
  inner : Option Inner
def Row.innerD (row : Row α) : Inner := row.inner.getD default
structure Batch (α : Type) where
  tag : String
  rows : Array (Row α)
structure SparseLabels where
  labels : Std.HashMap UInt64 String

`)
	for _, s := range samples {
		opts := celtolean.Options{PathAttrs: celtolean.PathAttrsForLeanType(s.leanType, s.domain)}
		if s.leanType == "Batch UInt32" || s.leanType == "Batch Int32" {
			opts.PathAttrs = map[string]celtolean.PathAttr{
				"": celtolean.PathMessage, "tag": celtolean.PathString, "rows[]": celtolean.PathMessage,
				"rows[*]": celtolean.PathMessage, "rows[*].count": s.domain,
				"rows[*].inner": celtolean.PathMessage, "rows[*].inner.qty": celtolean.PathUInt32,
			}
		}
		s.emit(opts)
	}
	// Single-expression cel2lean has no descriptor. Only Lean sees the type
	// of this, while a literal sequence is known even to the translator.
	for _, s := range []sample{
		evaluated("standalone_uint_map", "this[1u] == 'ok'", "Std.HashMap UInt64 String", `(Std.HashMap.ofList [(1, "ok")])`, 0, map[uint64]string{1: "ok"}),
		evaluated("standalone_uint_map_missing", "!(this[1u] == 'ok')", "Std.HashMap UInt64 String", `(Std.HashMap.ofList [(2, "ok")])`, 0, map[uint64]string{2: "ok"}),
		evaluated("standalone_uint_position", "['', 'ok'][dyn(1u)] == 'ok'", "String", `""`, 0, ""),
	} {
		s.emit(celtolean.Options{})
		samples = append(samples, s)
	}
	decimalBits := []uint64{0, 1, 2, 1<<52 - 1, 1 << 52, 1<<52 + 1, 1 << 63, 1<<63 + 1,
		0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001}
	// Cover every binary64 power of two, including the asymmetric rounding interval at 2^89.
	for exponent := -1074; exponent <= 1023; exponent++ {
		decimalBits = append(decimalBits, math.Float64bits(math.Ldexp(1, exponent)))
	}
	for _, value := range []float64{1e-7, 1e-6, 1e-5, 1e-4, 1e5, 1e6, 1e7, 1.0, 1.5, math.Pi, math.MaxFloat64} {
		bits := math.Float64bits(value)
		decimalBits = append(decimalBits, bits-1, bits, bits+1)
	}
	state := uint64(0x9e3779b97f4a7c15)
	for range 512 {
		state = state*6364136223846793005 + 1442695040888963407
		decimalBits = append(decimalBits, state)
	}
	fmt.Print(`
def checkDecimals (cases : Array (UInt64 × String)) : IO Unit := do
  for (bits, expected) in cases do
    let actual := Cel.toString (Float.ofBits bits)
    unless actual == expected do
      throw (IO.userError s!"decimal {bits}: expected {expected}, got {actual}")
    -- Formatting discards the sign and payload of NaN. Lean uses its canonical NaN.
    let parsed := if expected == "NaN" then 0x7ff8000000000000 else bits
    unless Cel.Decimal.parseBits? expected == some parsed do
      throw (IO.userError s!"double({expected}) should have bits {parsed}")
`)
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
	// Bound the depth of each generated do block as the corpus grows.
	for start := 0; start < len(samples); start += 64 {
		fmt.Printf("\ndef checkSamples%d : IO Unit := do\n", start/64)
		for _, s := range samples[start:min(start+64, len(samples))] {
			fmt.Printf("  unless %s %s == %t do\n    throw (IO.userError %s)\n", s.name, s.leanValue, s.want == types.True, celtolean.LeanString(s.name))
		}
	}
	// Elaborate the actual probe battery for a 131072-byte minimum match.
	fmt.Println(celtolean.RegexGuard("^(?:" + strings.Repeat("x", 256) + "){512}$"))
	emitRegexCases()
	fmt.Println("\nend SemanticCorpus\n\ndef main : IO Unit := do")
	fmt.Println("  SemanticCorpus.checkRegexes")
	for start := 0; start < len(samples); start += 64 {
		fmt.Printf("  SemanticCorpus.checkSamples%d\n", start/64)
	}
	for start := 0; start < len(decimalBits); start += 64 {
		fmt.Printf("  SemanticCorpus.checkDecimals SemanticCorpus.decimalCases%d\n", start/64)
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
