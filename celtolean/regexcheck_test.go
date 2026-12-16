package celtolean

import (
	"regexp"
	"regexp/syntax"
	"slices"
	"strings"
	"testing"
)

// TestRegexAccepted mirrors the `re acc:` battery in Test/RuntimeTest.lean
// (which asserts Cel.Regex.accepts on the same patterns) — keep both lists in
// sync. The Go gate may only be stricter than the Lean parser, never looser:
// anything accepted here must parse in Lean (the generated #guard verifies).
func TestRegexAccepted(t *testing.T) {
	accepted := []string{
		"",
		"abc",
		"^[a-z][a-z0-9-]*$",
		"^[a-z0-9_.\\-]+$",
		"\\d\\D\\w\\W\\s\\S",
		"\\x41\\x{1F600}",
		"a{2}b{3,}c{4,5}",
		"(?:ab|cd)+(e|f)?",
		"a{b",
		"a{2",
		"a{2,x}",
		"a{,3}",
		"^(cat|x{02}|dog)$",
		"^a{0}b{0,1}c{0,}$",
		"^a{00}b{01,}c{1,02}$",
		"a{999999999999999999999x}",
		"^a{1,2}?b{3,}?$",
		"(a{50}){20}",
		"((a{500}){0}){3}",
		"[]a]",
		"[a-]",
		"[-a]",
		"[a-z-_]",
		"a*?b+?c??",
		"^wgt-[0-9]{4,}$",
		"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$",
		"\\.\\*\\(\\)\\[\\]\\{\\}\\|\\^\\$\\\\",
		"\\n\\t\\r\\f\\v\\a\\0",
		"héllo wörld",
		"(a|)",
	}
	rejected := []string{
		"(?i)x",       // flags
		"\\bx",        // word boundary
		"(?P<n>x)",    // named group
		"(?=x)",       // lookahead
		"[[:alpha:]]", // unsupported POSIX class
		"a{513}",      // bound too large
		"a{3,2}",      // inverted bounds
		"{2}",         // missing operand
		"a{2}{3}",     // stacked quantifiers
		"a*?+",        // stacked after a non-greedy suffix
		"((a{0}){500}){3}",
		"(a{50}){21}", // RE2's nested product limit
		"[z-a]",       // reversed range
		"[abc",        // unterminated class
		"(ab",         // unterminated group
		"ab)",         // stray paren
		"ab\\",        // trailing backslash
		"\\q",         // unsupported escape
		"\\p{L}",      // unicode class
		"\\1",         // backreference-shaped escape
		"\\012",       // unsupported octal escape
		"*a",          // quantifier without operand
		"a**",         // RE2 rejects nested repetition
		"[]-a]",       // unsupported ']' as range start
		"\\x{110000}", // beyond max scalar
		"\\x{}z",      // RE2 rejects the empty brace escape
		"[a-\\d]",     // predicate as range endpoint
	}
	for _, pat := range accepted {
		if err := RegexAccepted(pat); err != nil {
			t.Errorf("RegexAccepted(%q) = %v, want accept", pat, err)
		}
	}
	for _, pat := range rejected {
		if err := RegexAccepted(pat); err == nil {
			t.Errorf("RegexAccepted(%q) accepted, want reject", pat)
		}
	}
}

// Exercise the subset counter directly so regexp.Compile cannot mask a
// missing charge. Each bar finishes a branch, even inside a capture.
func TestRegexRuneCharges(t *testing.T) {
	for _, tc := range []struct {
		pattern string
		want    int64
	}{
		{"^.$", 0}, {"éx", 6}, {"((éx))", 6}, {"(?:(?:éx))", 18},
		{"(?:ab|cd)", 8}, {"a|c|e", 12}, {"(?:a|c|e)", 30},
		{"[a-cb-df]", 12}, {`\W`, 30}, {"[a-z]{512}", 2},
		{"(?:ab){0}", 8}, {"(?:ab){512}", 8},
		{strings.Repeat("(?:", 1000) + strings.Repeat("a", 11200) + strings.Repeat(")", 1000), 33633600},
	} {
		p := reParser{rs: []rune(tc.pattern)}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		if p.runes != tc.want {
			t.Errorf("rune charges for %.48q = %d, want %d", tc.pattern, p.runes, tc.want)
		}
		_, err := regexp.Compile(tc.pattern)
		if tc.want > maxRegexRunes {
			if e, ok := err.(*syntax.Error); !ok || e.Code != syntax.ErrLarge {
				t.Fatalf("expected Go rune limit rejection, got %v", err)
			}
		} else if err != nil {
			t.Fatal(err)
		}
	}
}

// Exercise the subset parser independently of regexp.Compile, which
// already rejects oversized expressions before the Lean gate sees them.
func TestRegexCompiledSize(t *testing.T) {
	dots := "(?:(?:" + strings.Repeat(".", 3355) + "){500}){2}"
	for _, tc := range []struct {
		pattern string
		size    int
	}{
		{"", 1}, {"^é.$", 4}, {"()", 3}, {"(?:ab|cd)", 5},
		{"a|b", 3}, // count the original branches before Go merges the class
		{"a*", 3}, {"a+", 2}, {"a?", 2}, {"a{0}", 1}, {"a{0,}", 3},
		{"(?:ab){3,}", 7}, {"(?:ab){2,5}", 13}, {"(a){2}", 6},
		{dots + "a{443}", 3355443},
		{dots + "a{444}", 3355444},
		{"(?:" + dots + "a{443}){0}", 1},
		{"(?:" + dots + "a{444}){0}", 3355444},
	} {
		p := reParser{rs: []rune(tc.pattern)}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		if p.shape.size != tc.size {
			t.Errorf("instruction estimate for %q = %d, want %d", tc.pattern, p.shape.size, tc.size)
		}
	}

	// Go merges the alternatives into one character. The Lean program
	// retains all 3357 instructions per copy, so both subset gates reject.
	unmerged := "(?:(?:" + strings.Repeat("a|", 1678) + "a){500}){2}"
	if _, err := regexp.Compile(unmerged); err != nil {
		t.Fatal(err)
	}
	if err := RegexAccepted(unmerged); err == nil || !strings.Contains(err.Error(), "too large") {
		t.Errorf("unmerged alternatives: got %v, want size error", err)
	}
}

func TestRegexSizeCache(t *testing.T) {
	branch := "h(" + strings.Repeat(".{512}", 13) + ")"
	for _, pattern := range []string{
		"(?:" + strings.Repeat(branch+"|", 3) + branch + ")(?:ab|ac){512}",
		"(?:x{512}x{512}x{512}){0}a(?:" + strings.Repeat("q", 6554) + ")[a]{512}",
	} {
		if _, err := syntax.Parse(pattern, syntax.Perl); err == nil || err.(*syntax.Error).Code != syntax.ErrLarge {
			t.Fatalf("expected Go size rejection, got %v", err)
		}
		p := reParser{rs: []rune(pattern), groupClass: strings.Contains(pattern, ")[")}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		if p.shape.size > maxRegexSize || !p.cacheTooLarge() {
			t.Errorf("missing stale cache rejection for %q", pattern)
		}
	}
	const uuid = "[a-f0-9]{8}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{12}"
	for _, pattern := range []string{
		"(?:ab{3}|cd{4}){250}", "(?:shipping|inventory){512}",
		"^(?:a" + uuid + "|b" + uuid + ")$",
	} {
		if err := RegexAccepted(pattern); err != nil {
			t.Errorf("unexpected rejection of %q: %v", pattern, err)
		}
	}
}

// Exercise the subset parser directly. RegexAccepted also calls regexp.Compile,
// which would mask an underestimated height when Go rejects the pattern.
func TestRegexFactoredHeight(t *testing.T) {
	var height func(*syntax.Regexp) int
	height = func(re *syntax.Regexp) int {
		h := 1
		for _, child := range re.Sub {
			h = max(h, 1+height(child))
		}
		return h
	}
	fixed := strings.Repeat(".{2}", 8)
	for _, body := range []string{
		".....x|.....y",
		"..........x|..........y",
		"..........x|..........y|.....z|.z|z",
		"a|aa|aa|b",
		"a|b|(?:a|b|zz)",
		"(?:zz|a|b)|a|b",
		"[ab]|(?:(?:a|b)|zz)",
		"a|b|(?:a|b|(?:a|b|zz))",
		"(?:.....x|.....y)|.....z",
		"[ab]..[cd]..x|[ab]..[cd]..y",
		fixed + "x|" + fixed + "y",
	} {
		re, err := syntax.Parse(body, syntax.Perl)
		if err != nil {
			t.Fatal(err)
		}
		p := reParser{rs: []rune(body)}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		if got, want := p.shape.height(), height(re); got < want {
			t.Errorf("height bound for %q is %d, below Go's factored height %d", body, got, want)
		}
	}
}

func TestRegexMergedAlternationDepth(t *testing.T) {
	for _, body := range []string{
		"a|b|(?:a|b|zz)", "(?:zz|a|b)|a|b",
		"[ab]|(?:(?:a|b)|zz)", "a|b|(?:a|b|(?:a|b|zz))",
	} {
		pat := strings.Repeat("(", 998) + body + strings.Repeat(")", 998)
		if _, err := regexp.Compile(pat); err == nil {
			t.Errorf("Go accepted 998 captures around %q", body)
		}
		p := reParser{rs: []rune(pat)}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		if h := p.shape.height(); h <= 1000 {
			t.Errorf("height bound for 998 captures around %q = %d, want >1000", body, h)
		}
	}
}

func TestRegexMixedFolding(t *testing.T) {
	for _, pattern := range []string{
		"A.|[Aa]{2", "[Aa]x|A.", "A.|[aA]x", "A.|(?:A|a)x",
		"A{2}.|[Aa]{2,2}x", "pA.|p[Aa]x", "Δ.|[δΔ]x",
		`[A].|[\x41-\x41a]x`, `A.|[^\x00-@B-\x60b-\x{10ffff}]x`,
	} {
		if _, err := regexp.Compile(pattern); err != nil {
			t.Fatal(err)
		}
		if err := RegexAccepted(pattern); err == nil || !strings.Contains(err.Error(), "folded") {
			t.Errorf("RegexAccepted(%q) = %v, want mixed folding error", pattern, err)
		}
	}
	for _, pattern := range []string{"[Aa]{2", "B.|[Aa]{2", "[Aa].|[Aa]x", "A.|[A-Za-z]x", "A.|([Aa])x"} {
		if err := RegexAccepted(pattern); err != nil {
			t.Errorf("RegexAccepted(%q) = %v", pattern, err)
		}
	}
	if _, err := Translate("this.matches('A.|[Aa]{2')", Options{}); err == nil {
		t.Error("translated a pattern with mixed folding")
	}
}

// Every accepted pattern must yield a differential battery whose labels are
// exactly RE2's answers (codegen emits them in a single `#guard`, so
// the Lean engine re-decides them at compile time). The battery must contain
// at least one positive point for a satisfiable pattern, or it would certify
// nothing.
func TestRegexProbes(t *testing.T) {
	patterns := []string{
		"", "abc", "^[a-z][a-z0-9-]*$", "^[a-z_]+$", "^(cat|dog)$",
		"^wgt-[0-9]{4,}$", "\\d\\w", "(?:ab|cd)+(e|f)?", "^\\+?[0-9]{7,15}$",
		"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}$", "a{2}b{3,}c{4,5}",
	}
	for _, pat := range patterns {
		re := regexp.MustCompile(pat)
		probes := RegexProbes(pat)
		if len(probes) == 0 {
			t.Errorf("RegexProbes(%q) produced no probes", pat)
			continue
		}
		if len(probes) > maxProbes {
			t.Errorf("RegexProbes(%q) produced %d probes, want <= %d", pat, len(probes), maxProbes)
		}
		positives, seen := 0, map[string]bool{}
		for _, p := range probes {
			if want := re.MatchString(p.Input); p.Match != want {
				t.Errorf("RegexProbes(%q) labelled %q as %v, RE2 says %v", pat, p.Input, p.Match, want)
			}
			if seen[p.Input] {
				t.Errorf("RegexProbes(%q) repeated probe %q", pat, p.Input)
			}
			seen[p.Input] = true
			if p.Match {
				positives++
			}
		}
		if positives == 0 {
			t.Errorf("RegexProbes(%q) has no matching probe; the battery certifies nothing positive", pat)
		}
	}
	// An unparsable pattern yields nothing (the acceptance gate reports it).
	if got := RegexProbes("[a-"); got != nil {
		t.Errorf("RegexProbes on an invalid pattern = %v, want nil", got)
	}
}

func TestRegexProbeBranches(t *testing.T) {
	for _, tt := range []struct {
		pattern string
		matches []string
	}{
		{"^(cat|x{02}|dog)$", []string{"cat", "x{02}", "dog"}},
		{"^(cat|a?^x|dog)$", []string{"cat", "x", "dog"}},
		{"^(foo|)(^bar|baz)$", []string{"bar", "baz", "foobaz"}},
		{"^(foo$|bar)(|baz)$", []string{"foo", "bar", "barbaz"}},
		{"^((a|b){4}$|(x|y))z$", []string{"xz", "yz"}},
		{"^z(^(a|b){4}|(x|y))$", []string{"zx", "zy"}},
		// All 16 prefixes from the first branch exceed the byte limit
		// after concatenation. Keep the shorter alternative in the same class.
		{"^((a|b){4}|x)z{93}$", []string{"x" + strings.Repeat("z", 93)}},
		{"^((é|ø){4}|short)z{91}$", []string{"short" + strings.Repeat("z", 91)}},
		{"^(^foo|bar$){2}$", []string{"foobar"}},
		{"^(cat|xy?|dog)$", []string{"cat", "x", "xy", "dog"}},
		{strings.Repeat("(", 999) + "a|b" + strings.Repeat(")", 999), []string{"a", "b"}},
		{strings.Repeat("(", 998) + "\\((?:a|b)[(]" + strings.Repeat(")", 998), []string{"(a(", "(b("}},
		{"^pre(a|b|c|d|e|f|g|h|i|j|k|l)$", []string{
			"prea", "preb", "prec", "pred", "pree", "pref",
			"preg", "preh", "prei", "prej", "prek", "prel",
		}},
		{"^a(x|y(m|n|o)?|z){2}$", []string{"axx", "aymym", "aynyn", "ayoyo", "azz"}},
		{"^(a|b|c)\\|[|](x|y)$", []string{"a||x", "b||y", "c||x"}},
	} {
		if err := RegexAccepted(tt.pattern); err != nil {
			t.Fatal(err)
		}
		positive := map[string]bool{}
		for _, probe := range RegexProbes(tt.pattern) {
			positive[probe.Input] = probe.Match
		}
		for _, input := range tt.matches {
			if !positive[input] {
				t.Errorf("missing positive probe for %q on %q: %v", input, tt.pattern, positive)
			}
		}
	}
}

func TestRegexProbeBudget(t *testing.T) {
	// The last alternative is the only reachable prefix for ^bar. It must
	// survive the limit even when many ordinary alternatives come first.
	var arms []string
	for i := range 1024 {
		arms = append(arms, string(rune(0x400+i)))
	}
	pattern := "^(" + strings.Join(arms, "|") + "|)(^bar|baz)$"
	probes := RegexProbes(pattern)
	if len(probes) > maxProbes {
		t.Fatalf("got %d probes, limit %d", len(probes), maxProbes)
	}
	guard := RegexGuard(pattern)
	if strings.Count(guard, LeanString(pattern)) != 1 {
		t.Fatal("generated guard must bind the pattern exactly once")
	}
	if !strings.Contains(guard, `("bar", true)`) {
		t.Fatal("omitted the reachable ^bar branch")
	}
}

func TestRegexProbeWork(t *testing.T) {
	unit := strings.Repeat("x", 256)
	// A 131072-byte primary witness would make the Lean VM scan over
	// 17 billion instructions. Even a short witness can exceed the budget
	// when its pattern contains a large optional branch.
	for _, pattern := range []string{
		"^(?:" + unit + "){512}$",
		"^(?:" + unit + "){0,512}z{64}$",
		"^((a|b){4}|x)z{93}$",
		`^[^\x00-\x{d7ff}]z{93}$`,
		"^" + strings.Repeat("é", maxProbeBytes/2+1) + "$",
		"^" + strings.Repeat("a", maxProbeBytes) + "$",
	} {
		if err := RegexAccepted(pattern); err != nil {
			t.Fatal(err)
		}
		p := reParser{rs: []rune(pattern)}
		if err := p.parseAlt(); err != nil {
			t.Fatal(err)
		}
		probes := RegexProbes(pattern)
		if len(probes) == 0 {
			t.Fatal("expected bounded probes even when the positive witness is too large")
		}
		work := 0
		for _, probe := range probes {
			if len(probe.Input) > maxProbeBytes {
				t.Fatalf("probe has %d bytes, limit %d", len(probe.Input), maxProbeBytes)
			}
			work += (p.shape.size + 1) * (len(probe.Input) + 1)
		}
		if work > maxProbeWork {
			t.Fatalf("estimated probe work %d exceeds %d", work, maxProbeWork)
		}
	}
}

func TestRegexProbeFoldedClasses(t *testing.T) {
	// Go folds [Aa] into a case-insensitive literal. In the alternation,
	// Go 1.25.5 then factors out a case-sensitive A, dropping the lowercase
	// match. Keep both source witnesses, labelled by the original regexp.
	for _, tt := range []struct {
		pattern string
		want    []RegexProbe
	}{
		{"^[Aa]{2$", []RegexProbe{{"A{2", true}, {"a{2", true}}},
		{"^[Aa][Δδ]$", []RegexProbe{{"AΔ", true}, {"aδ", true}}},
		{"A.|[Aa]{2", []RegexProbe{{"A{2", true}, {"a{2", false}}},
	} {
		got := RegexProbes(tt.pattern)
		for _, want := range tt.want {
			if !slices.Contains(got, want) {
				t.Errorf("RegexProbes(%q) missing %+v in %v", tt.pattern, want, got)
			}
		}
	}
}

func TestRegexProbeSurrogates(t *testing.T) {
	// The first branch can match only if a surrogate is a valid input
	// character. Substituting U+FFFD would crowd out the reachable x.
	const pattern = `^([^\x00-\x{d7ff}\x{e000}-\x{10ffff}](a|b){4}|x)$`
	if err := RegexAccepted(pattern); err != nil {
		t.Fatal(err)
	}
	got := RegexProbes(pattern)
	for _, p := range got {
		if strings.ContainsRune(p.Input, '\uFFFD') {
			t.Errorf("surrogate generated a spurious witness %q", p.Input)
		}
	}
	if !slices.Contains(got, RegexProbe{"x", true}) {
		t.Errorf("RegexProbes(%q) missing positive probe for x in %v", pattern, got)
	}

	// This range also starts at D800, but ends at a valid scalar.
	const mixed = `^[^\x00-\x{d7ff}\x{e001}-\x{10ffff}]$`
	if got := RegexProbes(mixed); !slices.Contains(got, RegexProbe{"\ue000", true}) {
		t.Errorf("RegexProbes(%q) missing U+E000 in %v", mixed, got)
	}

	// U+E000 fits in the remaining three bytes. U+10FFFF does not.
	const bounded = `^[^\x00-\x{d7ff}]z{93}$`
	want := RegexProbe{"\ue000" + strings.Repeat("z", 93), true}
	if got := RegexProbes(bounded); !slices.Contains(got, want) {
		t.Errorf("RegexProbes(%q) missing 96-byte positive probe in %v", bounded, got)
	}
}

func TestClassRuneMinimum(t *testing.T) {
	// The shortest representative can come from a later range.
	if got, ok := classRune([]rune{0xd800, 0x10ffff, 0x80, 0x7ff}); !ok || got != 0x80 {
		t.Errorf("classRune = (%U, %t), want U+0080", got, ok)
	}
}
