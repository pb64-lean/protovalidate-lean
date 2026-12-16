package celtolean

// regexcheck.go is a faithful Go port of the pattern grammar of the Lean
// runtime regex engine (lean/Protovalidate/Cel/Regex.lean, namespace
// Cel.Regex.Parser). The Lean parser is the reference: a pattern accepted
// here MUST be accepted by the Lean engine, or the generated
// `#guard` checking `Cel.Regex.accepts` fails the Lean build (the backstop).
//
// The gate exists because Go's RE2 accepts a superset of the Lean engine
// ((?i) flags, \b, named classes, ...). A pattern outside the Lean subset
// would compile fine under an RE2-only check and then MATCH NOTHING at
// runtime — which is acceptance-unsound under negation (`!x.matches(...)`
// would degenerate to true). RegexAccepted rejects such patterns at
// generation time with a source-located error.
//
// regexp.Compile also checks RE2 syntax and resource limits. Both subset
// parsers reject POSIX named classes, multi-digit octal escapes and an
// unescaped ']' as a range start.

import (
	"fmt"
	"regexp"
	"regexp/syntax"
	"slices"
	"strings"
	"unicode"
)

// RegexAccepted reports whether pattern is inside the RE2 subset the Lean
// runtime engine supports (and free of known semantic divergences). A nil
// error means the pattern parses in the Lean engine with RE2 semantics.
func RegexAccepted(pattern string) error {
	if _, err := regexp.Compile(pattern); err != nil {
		return fmt.Errorf("invalid RE2 pattern: %v", err)
	}
	p := &reParser{rs: []rune(pattern), groupClass: strings.Contains(pattern, ")[")}
	if err := p.parseAlt(); err != nil {
		return err
	}
	if p.pos != len(p.rs) {
		return fmt.Errorf("unexpected ')'")
	}
	if p.shape.mixed {
		return fmt.Errorf("alternation may factor case-sensitive and folded literals together")
	}
	if p.shape.height() > 1000 {
		return fmt.Errorf("expression nests too deeply for Lean regex subset")
	}
	if p.runes > maxRegexRunes || p.shape.size > maxRegexSize || p.cacheTooLarge() {
		return fmt.Errorf("expression too large for Lean regex subset")
	}
	return nil
}

type reParser struct {
	rs         []rune
	pos        int
	bars       []int // actual alternation operators, for RegexProbes
	shape      reShape
	runes      int64 // cumulative parser.push charges, including re-pushed groups
	groupClass bool
	counted    bool
}

func (p *reParser) peek(i int) (rune, bool) {
	if p.pos+i < len(p.rs) {
		return p.rs[p.pos+i], true
	}
	return 0, false
}

// An escape yields either a literal rune or a character-class predicate.
const escPred rune = -1

// Mirrors Cel.Regex.Parser.Shape. Near Go's height limit, both gates
// reserve room for extra nodes created by common-prefix factoring.
type reShape struct {
	kind                string
	size                int // instruction estimate before factoring and class merging
	rootRunes           int // upper bound on len(re.Rune) at the next push
	cache               reCache
	level, width, steps int
	first               rune   // first rune of a literal run
	members             []rune // distinct members of a class, nil for more than two
	plain, folded       []rune // possible literal prefixes, including after factoring
	mixed               bool
}

func reAtom(kind string, height int) reShape {
	return reShape{kind: kind, level: height, width: 1, size: 1, cache: reCache{cost: 1, scale: 1}}
}

func (s reShape) height() int {
	switch s.kind {
	case "concat":
		return s.level + 1
	case "alt":
		return s.level + 1 + 2*s.steps
	}
	return s.level
}

func (s reShape) under(op string) int {
	if s.kind == op {
		return s.level
	}
	return s.height()
}

func (s reShape) literal() bool { return s.kind == "literal" || s.kind == "literals" }
func (s reShape) single() bool  { return s.kind == "literal" || s.kind == "class" }

func (s reShape) mayBeLiteral() bool {
	return s.literal() || s.kind == "concat" && s.rootRunes > 0 ||
		s.kind == "class" && (len(s.plain) > 0 || len(s.folded) > 0)
}

func (s reShape) classRunes() int {
	if s.kind == "literal" {
		return 2
	}
	if len(s.folded) > 0 {
		return max(4, s.rootRunes)
	}
	return s.rootRunes
}

// Go rewrites singleton classes and two-member simple-fold cycles to
// literals, including classes formed by merging single-rune alternatives.
// Three distinct members suffice to rule out either rewrite. Both parsers
// conservatively treat non-ASCII pairs as potential folds, without requiring
// a second copy of Go's Unicode tables in Lean.
func reClass(members ...rune) reShape {
	s := reAtom("class", 1)
	s.members = []rune{}
	for _, r := range members {
		if !slices.Contains(s.members, r) {
			s.members = append(s.members, r)
			if len(s.members) == 3 {
				return reAtom("class", 1)
			}
		}
	}
	switch len(s.members) {
	case 1:
		s.plain = s.members
	case 2:
		lo, hi := slices.Min(s.members), slices.Max(s.members)
		if hi > unicode.MaxASCII || 'A' <= lo && lo <= 'Z' && hi == lo+'a'-'A' {
			s.folded = []rune{lo}
		}
	}
	return s
}

// Inspect the class in isolation, before factoring can erase FoldCase.
func bracketShape(src string) (reShape, error) {
	re, err := syntax.Parse(src, syntax.Perl)
	if err != nil {
		return reShape{}, err
	}
	// Recover the cleaned endpoint count before push rewrites a class
	// into a literal or cleanAlt replaces it with a dot.
	var s reShape
	switch re.Op {
	case syntax.OpLiteral:
		r := re.Rune[0]
		if re.Flags&syntax.FoldCase != 0 {
			other := unicode.SimpleFold(r)
			s = reClass(r, other)
			s.rootRunes = 4
			if other == r+1 {
				s.rootRunes = 2
			}
		} else {
			s = reClass(r)
			s.rootRunes = 2
		}
	case syntax.OpCharClass:
		var rs []rune
		for i := 0; i < len(re.Rune) && len(rs) < 3; i += 2 {
			for r := re.Rune[i]; r <= re.Rune[i+1] && len(rs) < 3; r++ {
				rs = append(rs, r)
			}
		}
		s = reClass(rs...)
		s.rootRunes = len(re.Rune)
	default: // dot or all runes
		s = reAtom("class", 1)
		s.rootRunes = 2
		if re.Op == syntax.OpAnyCharNotNL {
			s.rootRunes = 4
		}
	}
	return s, nil
}

// Go 1.25.5 regexp/syntax.calcSize, applied to the same tree as Lean.
// Saturate at one past the limit so even nested products fit in an int.
const maxRegexSize = (128 << 20) / 40
const maxRegexRunes = (128 << 20) / 4

// Go 1.25.5's parser.reuse clears the height cache but retains sizes.
// A factored expression can therefore inherit a previous expression's size.
// Keep a separate upper bound for cached sizes. See Parser.Cache in Lean.
type reCache struct{ cost, scale, duplicates int }

func (p *reParser) mayCache() bool {
	// Counted repetitions can activate Go's cache. Without them the node
	// allocation count alone must reach maxRegexSize.
	return p.counted || len(p.rs)+1 >= maxRegexSize/16
}

func (p *reParser) cacheTooLarge() bool {
	c := p.shape.cache
	return (c.scale > 1 || p.groupClass) && c.cost > maxRegexSize/c.scale
}

func (c reCache) join(d reCache, duplicateWidth int) reCache {
	s := reCache{
		cost:  min(maxRegexSize+1, c.cost+d.cost),
		scale: int(min(maxRegexSize+1, int64(c.scale)*int64(d.scale))),
	}
	if duplicateWidth > 0 {
		s.cost++
		s.duplicates = c.duplicates + d.duplicates + duplicateWidth
	}
	return s
}

func (c reCache) repeat(lo, hi int) reCache {
	c.duplicates = 0
	if c.scale == 1 {
		// Retain the cost even when a later {0} drops the body.
		c.cost = min(maxRegexSize+1, max(c.cost, reRepeatSize(c.cost, lo, hi)))
	} else {
		copies := max(1, lo, hi)
		c.cost += reRepeatSize(1, lo, hi) - copies
		c.scale = min(maxRegexSize+1, c.scale*copies)
	}
	return c
}

func reRepeatSize(size, lo, hi int) int {
	switch {
	case size > maxRegexSize:
		return size // an enclosing {0} cannot erase an oversized subexpression
	case hi < 0 && lo == 0:
		return size + 2
	case hi < 0:
		return lo*size + 1
	default:
		return max(1, hi*size+(hi-lo))
	}
}

func reWrap(a reShape, fixed bool, size int) reShape {
	s := reAtom("atom", a.height()+1)
	s.size = min(maxRegexSize+1, size)
	s.cache = a.cache
	s.mixed = a.mixed
	// Only fixed repeats of a single character can themselves be factored.
	if fixed && a.single() {
		s.plain, s.folded = a.plain, a.folded
	}
	return s
}

func reConcat(a, b reShape) reShape {
	kind := "concat"
	if a.literal() && b.literal() {
		kind = "literals"
	}
	rootRunes := 0
	if a.mayBeLiteral() && b.mayBeLiteral() {
		rootRunes = a.width + b.width
	}
	return reShape{kind: kind, rootRunes: rootRunes, level: max(a.under("concat"), b.under("concat")),
		size:  min(maxRegexSize+1, a.size+b.size),
		cache: a.cache.join(b.cache, 0),
		width: a.width + b.width, first: a.first, mixed: a.mixed || b.mixed,
		plain: append(a.plain, b.plain...), folded: append(a.folded, b.folded...)}
}

func intersects(a, b []rune) bool {
	for _, r := range a {
		if slices.Contains(b, r) {
			return true
		}
	}
	return false
}

func reAlt(a, b reShape) reShape {
	size := min(maxRegexSize+1, a.size+b.size+1)
	if a.single() && b.single() {
		s := reAtom("class", 1)
		if a.members != nil && b.members != nil {
			s = reClass(append(a.members, b.members...)...)
		}
		s.size = size
		s.rootRunes = a.classRunes() + b.classRunes()
		s.cache = reCache{cost: min(maxRegexSize+1, a.cache.cost+b.cache.cost+1), scale: 1}
		return s
	}
	// Go flattens nested alternatives after merging adjacent classes.
	// Source initials need not survive. Each extraction consumes at least
	// one branch atom and adds at most a concat and a suffix alternative.
	width := max(a.width, b.width)
	steps := width
	if a.literal() && b.literal() {
		// Two literal runs have at most one common prefix. Preserve their
		// full width for any enclosing alternation that flattens this one.
		steps = 0
		if a.first == b.first {
			steps = 1
		}
	}
	// regexp/syntax.factor's second round calls Regexp.Equal, which
	// compares literal runes without checking FoldCase (Go 1.25.5).
	mixed := a.mixed || b.mixed || intersects(a.folded, b.plain) || intersects(b.folded, a.plain)
	return reShape{kind: "alt", level: max(a.under("alt"), b.under("alt")), width: width, steps: steps, mixed: mixed,
		size:  size,
		cache: a.cache.join(b.cache, min(a.width, b.width)),
		plain: append(b.plain, a.plain...), folded: append(b.folded, a.folded...)}
}

func hexVal(c rune) (int, bool) {
	switch {
	case c >= '0' && c <= '9':
		return int(c - '0'), true
	case c >= 'a' && c <= 'f':
		return int(c-'a') + 10, true
	case c >= 'A' && c <= 'F':
		return int(c-'A') + 10, true
	}
	return 0, false
}

func isValidChar(n int) bool {
	return n < 0xd800 || (0xdfff < n && n < 0x110000)
}

// escape consumes an escape sequence (after the backslash), mirroring
// Parser.escape.
func (p *reParser) escape() (rune, error) {
	c, ok := p.peek(0)
	if !ok {
		return 0, fmt.Errorf("trailing backslash")
	}
	p.pos++
	switch c {
	case 'd', 'D', 'w', 'W', 's', 'S':
		return escPred, nil
	case '0':
		// Only the single-digit NUL escape is supported.
		if c1, ok := p.peek(0); ok && c1 >= '0' && c1 <= '9' {
			return 0, fmt.Errorf("unsupported octal escape")
		}
		return 0, nil
	case 'n', 't', 'r', 'f', 'v', 'a':
		return map[rune]rune{'n': '\n', 't': '\t', 'r': '\r', 'f': '\f', 'v': '\v', 'a': '\a'}[c], nil
	case 'x':
		if c1, ok := p.peek(0); ok && c1 == '{' {
			p.pos++
			n, digits := 0, 0
			for {
				ch, ok := p.peek(0)
				if !ok {
					return 0, fmt.Errorf("unterminated \\x{...} escape")
				}
				if ch == '}' {
					p.pos++
					break
				}
				v, isHex := hexVal(ch)
				if !isHex {
					return 0, fmt.Errorf("invalid \\x{...} escape")
				}
				if n < 0x110000 {
					n = n*16 + v
				}
				digits++
				p.pos++
			}
			if digits == 0 || !isValidChar(n) {
				return 0, fmt.Errorf("invalid \\x{...} escape")
			}
			return rune(n), nil
		}
		h1, ok1 := p.peek(0)
		h2, ok2 := p.peek(1)
		if !ok1 || !ok2 {
			return 0, fmt.Errorf("truncated \\x escape")
		}
		v1, hex1 := hexVal(h1)
		v2, hex2 := hexVal(h2)
		if !hex1 || !hex2 {
			return 0, fmt.Errorf("invalid \\xHH escape")
		}
		p.pos += 2
		return rune(16*v1 + v2), nil
	default:
		if c > unicode.MaxASCII || unicode.IsLetter(c) || unicode.IsDigit(c) {
			return 0, fmt.Errorf("unsupported escape \\%c", c)
		}
		return c, nil
	}
}

// classItems mirrors Parser.classItems/classRange: the interior of a
// character class after '[' and an optional '^'. first admits ']' as a
// literal.
func (p *reParser) classItems(first bool) error {
	for {
		c, ok := p.peek(0)
		if !ok {
			return fmt.Errorf("unterminated character class")
		}
		switch {
		case c == ']' && !first:
			p.pos++
			return nil
		case c == ']': // first position: a literal in the Lean parser
			// RE2 also allows it to start a range ("[]-a]").
			if c1, ok := p.peek(1); ok && c1 == '-' {
				if c2, ok := p.peek(2); ok && c2 != ']' {
					return fmt.Errorf("unsupported ']' as range start")
				}
			}
			p.pos++
		case c == '[':
			if c1, ok := p.peek(1); ok && c1 == ':' {
				return fmt.Errorf("unsupported POSIX named class")
			}
			p.pos++
			if err := p.classRange(); err != nil {
				return err
			}
		case c == '\\':
			p.pos++
			kind, err := p.escape()
			if err != nil {
				return err
			}
			if kind != escPred {
				if err := p.classRange(); err != nil {
					return err
				}
			}
		default:
			p.pos++
			if err := p.classRange(); err != nil {
				return err
			}
		}
		first = false
	}
}

// classRange mirrors Parser.classRange: after a literal class element, either
// the high end of a range or nothing.
func (p *reParser) classRange() error {
	c, ok := p.peek(0)
	if !ok || c != '-' {
		return nil
	}
	c1, ok1 := p.peek(1)
	if !ok1 {
		return nil // "[a-" fails later as unterminated
	}
	switch c1 {
	case ']':
		// Trailing '-' is a literal; leave it for classItems.
		return nil
	case '\\':
		p.pos += 2
		kind, err := p.escape()
		if err != nil {
			return err
		}
		if kind == escPred {
			return fmt.Errorf("invalid range endpoint")
		}
		return nil
	default:
		p.pos += 2
		return nil
	}
}

func (p *reParser) parseClass() error {
	if c, ok := p.peek(0); ok && c == '^' {
		p.pos++
	}
	return p.classItems(true)
}

func (p *reParser) parseAlt() error {
	var branches []reShape
	if err := p.parseConcat(); err != nil {
		return err
	}
	for {
		c, ok := p.peek(0)
		if !ok || c != '|' {
			// Lean parses alternatives from the right.
			for i := len(branches) - 1; i >= 0; i-- {
				p.shape = reAlt(branches[i], p.shape)
			}
			// Go factors all branches at once when closing this group.
			// Disjoint literal prefixes cannot trigger any extraction.
			if p.shape.steps > 0 && p.mayCache() {
				c := &p.shape.cache
				c.scale = int(min(maxRegexSize+1, int64(c.scale)*(1+3*int64(c.duplicates))))
				c.duplicates = 0
			}
			p.runes += int64(p.shape.rootRunes) // alternate
			return nil
		}
		branches = append(branches, p.shape)
		p.bars = append(p.bars, p.pos)
		p.pos++
		if err := p.parseConcat(); err != nil {
			return err
		}
	}
}

func (p *reParser) parseConcat() error {
	p.shape = reAtom("empty", 1)
	for {
		c, ok := p.peek(0)
		if !ok || c == '|' || c == ')' {
			p.runes += int64(p.shape.rootRunes) // concat, once per branch
			return nil
		}
		prev := p.shape
		if err := p.parseRepeat(); err != nil {
			return err
		}
		if prev.kind != "empty" {
			p.shape = reConcat(prev, p.shape)
		}
	}
}

func (p *reParser) parseRepeat() error {
	if err := p.parseAtom(); err != nil {
		return err
	}
	// The atom (including a closed group) is pushed before any repeat.
	// A repeat has no rune slice of its own.
	p.runes += int64(p.shape.rootRunes)
	return p.quantify()
}

const maxRepeatBound = 512

// quantify consumes at most one quantifier and its optional non-greedy
// suffix. regexp.Compile has already rejected stacked quantifiers, reversed
// ranges and excessive nesting. Only complete RE2 counts consume a brace.
func (p *reParser) quantify() error {
	c, ok := p.peek(0)
	if !ok {
		return nil
	}
	lo, hi := 0, -1
	switch c {
	case '*', '+', '?':
		if c == '+' {
			lo = 1
		} else if c == '?' {
			hi = 1
		}
		p.pos++
	case '{':
		var next int
		lo, next, ok = p.count(p.pos + 1)
		if !ok {
			return nil
		}
		hi = lo
		if c, _ := p.at(next); c == ',' {
			next++
			hi = -1 // open upper bound
			if c, _ := p.at(next); c != '}' {
				hi, next, ok = p.count(next)
				if !ok {
					return nil
				}
			}
		}
		if c, _ := p.at(next); c != '}' {
			return nil
		}
		if lo > maxRepeatBound || hi > maxRepeatBound {
			return fmt.Errorf("repetition bound too large")
		}
		p.pos = next + 1
	default:
		return nil
	}
	p.shape = reWrap(p.shape, lo == hi, reRepeatSize(p.shape.size, lo, hi))
	p.shape.cache = p.shape.cache.repeat(lo, hi)
	p.counted = p.counted || max(lo, hi) > 1
	if c, _ := p.peek(0); c == '?' {
		p.pos++
	}
	return nil
}

func (p *reParser) at(i int) (rune, bool) {
	if i < len(p.rs) {
		return p.rs[i], true
	}
	return 0, false
}

// Like regexp/syntax.parseInt, a count is either 0 or a nonzero digit
// followed by digits. Saturate above the subset limit until we see whether
// this is actually a quantifier or just literal text.
func (p *reParser) count(i int) (val, next int, ok bool) {
	next = i
	for next < len(p.rs) && p.rs[next] >= '0' && p.rs[next] <= '9' {
		val = min(maxRepeatBound+1, val*10+int(p.rs[next]-'0'))
		next++
	}
	return val, next, next > i && (next == i+1 || p.rs[i] != '0')
}

func (p *reParser) parseAtom() error {
	c, ok := p.peek(0)
	if !ok {
		return fmt.Errorf("expected atom")
	}
	switch c {
	case '(':
		p.pos++
		capturing := true
		if c1, ok := p.peek(0); ok && c1 == '?' {
			if c2, ok := p.peek(1); ok && c2 == ':' {
				p.pos += 2
				capturing = false
			} else {
				return fmt.Errorf("unsupported (?...) group")
			}
		}
		if err := p.parseAlt(); err != nil {
			return err
		}
		if c1, ok := p.peek(0); !ok || c1 != ')' {
			return fmt.Errorf("unterminated group")
		}
		p.pos++
		if capturing {
			p.shape = reWrap(p.shape, false, p.shape.size+2)
			p.shape.cache.cost += 2
			p.shape.cache.duplicates = 0
		} else if p.shape.kind == "empty" {
			p.shape = reAtom("atom", 1)
		}
		return nil
	case '[':
		p.pos++
		start := p.pos - 1
		if err := p.parseClass(); err != nil {
			return err
		}
		s, err := bracketShape(string(p.rs[start:p.pos]))
		if p.groupClass && p.mayCache() && s.members != nil {
			s.cache.cost = min(maxRegexSize+1, len(p.rs))
		}
		p.shape = s
		return err
	case '\\':
		p.pos++
		lit, err := p.escape()
		if err != nil {
			return err
		}
		if lit == escPred {
			p.shape, err = bracketShape(string(p.rs[p.pos-2 : p.pos]))
			return err
		}
		c = lit
	case '*', '+', '?':
		return fmt.Errorf("quantifier without operand")
	case '.':
		p.pos++
		p.shape = reAtom("class", 1)
		return nil
	case '^', '$':
		p.pos++
		p.shape = reAtom("atom", 1)
		return nil
	default:
		p.pos++
	}
	p.shape = reAtom("literal", 1)
	p.shape.rootRunes = 1
	p.shape.first = c
	p.shape.members = []rune{c}
	p.shape.plain = []rune{c}
	return nil
}
