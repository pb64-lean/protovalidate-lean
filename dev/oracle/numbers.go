package main

import (
	"encoding/json"
	"math"
	"os"
	"regexp"
	"strconv"
	"strings"

	"github.com/google/cel-go/common/types"
)

var out = json.NewEncoder(os.Stdout)

func emit(v any) {
	if err := out.Encode(v); err != nil {
		panic(err)
	}
}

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

	emit(inputs)
	var cases [][2]any
	for _, pattern := range patterns {
		var labels []bool
		if re, err := regexp.Compile(pattern); err == nil {
			for _, x := range inputs {
				labels = append(labels, re.MatchString(x))
			}
		}
		cases = append(cases, [2]any{pattern, labels})
	}
	emit(cases)
	emit(regexp.MustCompile("A.|[Aa]{2").MatchString("a{2"))
}

func emitNumbers() {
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

	// Lean's JSON codec represents UInt64 as a string, preserving every bit.
	word := func(v uint64) string { return strconv.FormatUint(v, 10) }
	var doubles [][2]string
	for _, bits := range decimalBits {
		v := types.Double(math.Float64frombits(bits)).ConvertToType(types.StringType).Value().(string)
		doubles = append(doubles, [2]string{word(bits), v})
	}
	emit(doubles)
	integerMagnitudes := []uint64{0, 1, 2, 1<<52 - 1, 1 << 52, 1<<52 + 1,
		1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<53 + 2, 1<<53 + 3,
		1<<63 - 1, 1 << 63, 1<<63 + 1, math.MaxUint64}
	for range 512 {
		state = state*6364136223846793005 + 1442695040888963407
		integerMagnitudes = append(integerMagnitudes, state)
	}

	var conversions [][2]string
	for _, n := range integerMagnitudes {
		conversions = append(conversions, [2]string{word(n), word(math.Float64bits(float64(n)))})
	}
	emit(conversions)
	var singles [][2]any
	bits32 := []uint32{0, 1, 2, 1<<23 - 1, 1 << 23, 1<<23 + 1, 1 << 31, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00001}
	for exponent := -149; exponent <= 127; exponent++ {
		n := math.Float32bits(float32(math.Ldexp(1, exponent)))
		bits32 = append(bits32, n-1, n, n+1)
	}
	for _, n := range integerMagnitudes {
		bits32 = append(bits32, uint32(n))
	}
	for _, bits := range bits32 {
		s := strconv.FormatFloat(float64(math.Float32frombits(bits)), 'g', -1, 32)
		singles = append(singles, [2]any{bits, s})
	}
	emit(singles)
}

func main() {
	checkCEL(os.Args[1])
	emitRegexCases()
	emitNumbers()
}
