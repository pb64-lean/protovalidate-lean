package celtolean

// regexprobe.go turns the generator's *belief* about a literal pattern into
// something the Lean build actually checks.
//
// RegexAccepted (regexcheck.go) only certifies that a pattern is inside the
// Lean engine's grammar; it makes no claim about the language the pattern
// denotes, and the Go port is not formalized. So agreement between the two
// engines rests on review plus mirrored test batteries — for the patterns
// those batteries happen to contain.
//
// RegexProbes narrows that gap per generated pattern: it derives probe strings
// from the pattern's own RE2 syntax tree, labels each with Go's RE2 engine
// (the reference `matches` semantics), and lets codegen emit the labels as
// a single `#guard` per pattern. Every emitted probe is then re-decided by
// the Lean engine at compile time, so a language-level disagreement between
// RE2 and `Cel.Regex` on that pattern fails the build.
//
// This is differential testing, not equivalence: agreement on finitely many
// probe strings does not prove the languages coincide (see README).

import (
	"fmt"
	"regexp"
	"regexp/syntax"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// RegexProbe is one differential test point: Match is what Go's RE2 engine
// answers for `Input =~ pattern` (protovalidate's `matches` is a partial
// match, i.e. an unanchored search).
type RegexProbe struct {
	Input string `json:"input"`
	Match bool   `json:"match"`
}

// Bound both witness construction and the entire battery run by Lean's
// Pike VM at elaboration time. Each input position, including the initial
// one, can scan the full program. UTF-8 bytes upper-bound character count.
const (
	maxProbes     = 16
	maxProbeBytes = 96
	maxProbeWork  = 1 << 22 // program instructions × input positions
)

// RegexProbes derives probe strings for a literal pattern and labels them with
// Go's RE2 engine. The pattern must already have passed RegexAccepted; an
// unparsable pattern yields no probes (the acceptance gate reports it).
func RegexProbes(pattern string) []RegexProbe {
	re, err := regexp.Compile(pattern)
	if err != nil {
		return nil
	}
	p := reParser{rs: []rune(pattern)}
	if err := p.parseAlt(); err != nil {
		return nil
	}
	positions := maxProbeWork / (p.shape.size + 1) // include the final .done
	tree, err := p.probeTree()
	if err != nil {
		// The marker captures can exceed Go's tree-depth limit even for a
		// valid pattern. Original captures are irrelevant to a Boolean walk.
		plain := reParser{rs: []rune(nonCapturingGroups(pattern))}
		if err = plain.parseAlt(); err == nil {
			tree, err = plain.probeTree()
		}
	}
	if err != nil {
		// Still at a compiler limit. Retain probes from the original tree.
		tree, err = syntax.Parse(pattern, syntax.Perl)
		if err != nil {
			return nil
		}
	}

	seen := map[string]bool{}
	var inputs []string
	add := func(s string) {
		if len(inputs) >= maxProbes || len(s) > maxProbeBytes || len(s)+1 > positions || seen[s] {
			return
		}
		positions -= len(s) + 1
		seen[s] = true
		inputs = append(inputs, s)
	}
	// Give reachable witnesses first choice of the shared budget.
	for _, w := range witnesses(tree) {
		add(w.text)
	}
	// Perturbations can exercise either side of an anchored pattern.
	for _, w := range inputs {
		if w == "" {
			continue
		}
		add(w + "!")
		add("!" + w)
		add(strings.ToUpper(w))
		_, n := utf8.DecodeRuneInString(w)
		add(w[n:])
	}
	// Include a few fixed inputs when space remains.
	for _, s := range []string{"", "a", "0", "-"} {
		add(s)
	}

	sort.Strings(inputs)
	probes := make([]RegexProbe, 0, len(inputs))
	for _, in := range inputs {
		probes = append(probes, RegexProbe{Input: in, Match: re.MatchString(in)})
	}
	return probes
}

// RegexGuard emits one closed Lean expression so the literal occurs just
// once even for patterns with many branches and a large common prefix.
func RegexGuard(pattern string) string {
	var tests []string
	for _, probe := range RegexProbes(pattern) {
		tests = append(tests, fmt.Sprintf("(%s, %t)", LeanString(probe.Input), probe.Match))
	}
	return "#guard\n  let pattern := " + LeanString(pattern) +
		"\n  Cel.Regex.accepts pattern &&\n    [" + strings.Join(tests, ",\n     ") +
		"].all fun (input, expected) => Cel.regexMatch input pattern == expected"
}

func (p *reParser) probeTree() (*syntax.Regexp, error) {
	// Even before Simplify, syntax.Parse folds a|b|c into a single
	// character class. Empty captures keep each alternative visible to the
	// walk, without changing the language. Only mark real operators, never
	// escaped bars or bars inside a class. Label using the original pattern.
	var marked strings.Builder
	start := 0
	for _, bar := range p.bars {
		marked.WriteString(string(p.rs[start:bar]))
		marked.WriteString("()|()")
		start = bar + 1
	}
	marked.WriteString(string(p.rs[start:]))
	return syntax.Parse(marked.String(), syntax.Perl)
}

// Skip escapes and classes with the same grammar as the acceptance gate.
func nonCapturingGroups(pattern string) string {
	p := reParser{rs: []rune(pattern)}
	var b strings.Builder
	start := 0
	for p.pos < len(p.rs) {
		c := p.rs[p.pos]
		p.pos++
		switch c {
		case '\\':
			if _, err := p.escape(); err != nil {
				return pattern
			}
		case '[':
			if err := p.parseClass(); err != nil {
				return pattern
			}
		case '(':
			if next, _ := p.peek(0); next != '?' {
				b.WriteString(string(p.rs[start:p.pos]))
				b.WriteString("?:")
				start = p.pos
			}
		}
	}
	b.WriteString(string(p.rs[start:]))
	return b.String()
}

// Anchors constrain which adjacent subexpressions may consume text.
type witness struct {
	text       string
	start, end bool
}

type choices []witness

// Budget each boundary condition separately. A nonempty suffix rules out
// every prefix ending in $, and a nonempty prefix rules out suffixes starting
// with ^. An adjacent anchor can also require an empty alternative.
func (out *choices) add(w witness) {
	if len(w.text) > maxProbeBytes {
		return
	}
	sameBoundary, shortest := 0, maxProbeBytes
	for i, v := range *out {
		if v == w {
			return
		}
		if v.start == w.start && v.end == w.end && (v.text == "") == (w.text == "") {
			sameBoundary++
			shortest = min(shortest, len(v.text))
			if sameBoundary == maxProbes {
				// Only a shortest witness may fit after concatenation.
				// Keep earlier branches in order and break ties in their favor.
				if len(w.text) < shortest {
					(*out)[i] = w
				}
				return
			}
		}
	}
	*out = append(*out, w)
}

// Try corresponding branches first, then cross them. For (foo|)(^bar|baz)
// zipping alone would miss both "bar" and "foobaz".
func concatChoices(left, right choices) choices {
	var out choices
	for offset := range right {
		for i, a := range left {
			b := right[(i+offset)%len(right)]
			if a.end && b.text != "" || b.start && a.text != "" || len(a.text)+len(b.text) > maxProbeBytes {
				continue
			}
			out.add(witness{a.text + b.text, a.start || b.start, a.end || b.end})
		}
	}
	return out
}

// Walk the admitted syntax, including both minimum and optional counts.
// RE2 decides the label independently, using the unmodified pattern.
func witnesses(r *syntax.Regexp) choices {
	switch r.Op {
	case syntax.OpNoMatch:
		return nil
	case syntax.OpBeginText:
		return choices{{start: true}}
	case syntax.OpEndText:
		return choices{{end: true}}
	case syntax.OpLiteral:
		if len(r.Rune) > maxProbeBytes {
			return nil
		}
		text := string(r.Rune)
		var out choices
		out.add(witness{text: text})
		// Go rewrites pairs like [Aa] to folded literals and may join
		// adjacent pairs. Exercise both members of each fold cycle.
		if r.Flags&syntax.FoldCase != 0 {
			out.add(witness{text: strings.Map(unicode.SimpleFold, text)})
		}
		return out
	case syntax.OpCharClass:
		c, ok := classRune(r.Rune)
		if !ok {
			return nil
		}
		return choices{{text: string(c)}}
	case syntax.OpAnyChar, syntax.OpAnyCharNotNL:
		return choices{{text: "a"}}
	case syntax.OpCapture, syntax.OpPlus:
		return witnesses(r.Sub[0])
	case syntax.OpConcat:
		out := choices{{}}
		for _, sub := range r.Sub {
			out = concatChoices(out, witnesses(sub))
			if len(out) == 0 {
				return nil
			}
		}
		return out
	case syntax.OpAlternate:
		var out choices
		for _, sub := range r.Sub {
			for _, w := range witnesses(sub) {
				out.add(w)
			}
		}
		return out
	case syntax.OpStar, syntax.OpQuest:
		out := choices{{}}
		for _, w := range witnesses(r.Sub[0]) {
			out.add(w)
		}
		return out
	case syntax.OpRepeat:
		out := choices{{}}
		if r.Max == 0 {
			return out
		}
		units := witnesses(r.Sub[0])
		for range r.Min {
			out = concatChoices(out, units)
			if len(out) == 0 {
				return nil
			}
		}
		if r.Max > r.Min || r.Max < 0 && r.Min == 0 {
			for _, w := range concatChoices(out, units) {
				out.add(w)
			}
		}
		return out
	}
	return choices{{}}
}

// UTF-8 length is nondecreasing in scalar value. Take the least valid
// scalar across all ranges, skipping the surrogate block left by negation.
func classRune(ranges []rune) (rune, bool) {
	var best rune
	found := false
	for i := 0; i+1 < len(ranges); i += 2 {
		cand, hi := ranges[i], ranges[i+1]
		if cand >= 0xd800 && cand <= 0xdfff {
			cand = 0xe000
		}
		if cand <= hi && utf8.ValidRune(cand) && (!found || cand < best) {
			best, found = cand, true
		}
	}
	return best, found
}
