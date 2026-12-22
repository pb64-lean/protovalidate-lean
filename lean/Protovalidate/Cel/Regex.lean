module

public import CommonUtils.Pattern.Regex

/-! CEL uses the shared parser, compiler and Pike VM with Go's code point budgets. -/

@[expose] public section

namespace Cel.Regex

export CommonUtils.Pattern.Regex (Ranges Ast Inst Prog compileAst search)

namespace Parser

open CommonUtils.Pattern.Regex.Parser
export CommonUtils.Pattern.Regex.Parser (parseAlt)

def shape := shapeWithCache 1 false

/-- Go counts U+D800..U+DFFF even though no input scalar can match there.
Recover this bit per class before negation discards the gap. -/
def coversGap (rs : Ranges) : Bool :=
  rs.any fun r => r.lo.toNat < 0xd800 && 0xdfff < r.hi.toNat

def classGaps : List Char → List Bool
  | [] => []
  | '[' :: cs =>
    let head := stripClassNegation cs
    match classItemsCore head.rest true [] with
    | .error _ => []
    | .ok p => (head.value != coversGap p.value) :: classGaps p.rest
  | '\\' :: cs =>
    match escapeCore cs with
    | .error _ => []
    | .ok p =>
      let tail := classGaps p.rest
      match p.value with
      | .pred rs => coversGap rs :: tail
      | .char _ => tail
  | _ :: cs => classGaps cs
termination_by cs => cs.length
decreasing_by
  · exact Nat.lt_succ_of_le (p.suffix.trans head.suffix).length_le
  · exact Nat.lt_succ_of_le p.suffix.length_le
  · exact Nat.lt_succ_self _

/-- An extra interval appears exactly when both neighbors differ from the gap.
A class containing the gap is too large to fold into a literal. -/
def bracketShape (rs : Ranges) (gap : Bool) : Shape :=
  let extra := rs.test (Char.ofNat 0xd7ff) != gap && rs.test (Char.ofNat 0xe000) != gap
  let n := bracketRunes rs + if extra then 2 else 0
  { classShape (if gap then none else smallClass rs) with runes := n, rootRunes := n }

def goShape (literalBound : Nat) (started : Bool) : Ast → StateM (List Bool) Shape
  | .bracket rs => do
    let gaps ← get
    set gaps.tail
    let s := bracketShape rs (gaps.headD false)
    return if started && s.members.isSome then { s with cache := { cost := literalBound } } else s
  | .group a => do
    let s ← goShape literalBound started a
    return { s with runes := s.closeRunes a + s.rootRunes, cache := s.closeCache started }
  | .capture a => do
    let s ← goShape literalBound started a
    let c := s.closeCache started
    return { wrapShape s false (s.size + 2) with
      runes := s.closeRunes a, cache := { c with cost := c.cost + 2, duplicates := 0 } }
  | .repeatCount a lo hi => do
    let s ← goShape literalBound started a
    return { wrapShape s (hi == some lo) (repeatSize s.size lo hi) with cache := s.cache.repeatCount lo hi }
  | .concat a b => do
    let l ← goShape literalBound started a
    let r ← goShape literalBound (started || l.cache.counted) b
    return {
      kind := if l.literal && r.literal then .literals else .concat
      size := l.size + r.size
      runes := l.runes + r.runes
      rootRunes := if l.mayBeLiteral && r.mayBeLiteral then l.width + r.width else 0
      cache := l.cache.join r.cache
      level := max (l.under .concat) (r.under .concat)
      width := l.width + r.width
      first := l.first
      plain := l.plain ++ r.plain
      folded := l.folded ++ r.folded
      mixed := l.mixed || r.mixed }
  | .alt a b => do
    let l ← goShape literalBound started a
    let r ← goShape literalBound (started || l.cache.counted) b
    let size := l.size + r.size + 1
    let runes := l.branchRunes a + r.branchRunes b
    if l.single && r.single then
      let s := classShape (do
        let members := ((← l.members) ++ (← r.members)).eraseDups
        guard (members.length ≤ 2)
        return members)
      return { s with
        size, runes, rootRunes := l.classRunes + r.classRunes
        cache := { cost := l.cache.cost + r.cache.cost + 1 } }
    else
      let width := max l.width r.width
      let steps := if l.literal && r.literal then (if l.first == r.first then 1 else 0) else width
      return {
        kind := .alt
        cache := l.cache.join r.cache (min l.width r.width)
        level := max (l.under .alt) (r.under .alt)
        size, runes, width, steps
        plain := l.plain ++ r.plain
        folded := l.folded ++ r.folded
        mixed := l.mixed || r.mixed || l.folded.any r.plain.contains || r.folded.any l.plain.contains }
  | a => pure (shapeWithCache literalBound started a)

def patternShape (chars : List Char) (literalBound : Nat) (started : Bool) (a : Ast) : Shape :=
  if chars.contains '[' then (goShape literalBound started a).run' (classGaps chars)
  else shapeWithCache literalBound started a

def parse (pattern : String) : Except String Ast := do
  let chars := pattern.toList
  let (a, rest) ← parseAlt chars
  if !rest.isEmpty then throw "unexpected ')'"
  let groupClass := groupBeforeClass chars
  let length := chars.length
  let started := decide (length + 1 ≥ maxSize / 16)
  let s := patternShape chars (if groupClass then length else 1) started a
  if s.closeRunes a > maxRunes then throw "expression has too many runes"
  if s.mixed then throw "alternation may factor case-sensitive and folded literals together"
  if s.height > maxHeight then throw "expression nests too deeply"
  if s.size > maxSize then throw "expression too large"
  let cache := s.closeCache started
  if (cache.scale > 1 || groupClass) && cache.cost * cache.scale > maxSize then
    throw "cached expression too large"
  return a

end Parser

def compile (pattern : String) : Except String (Prog × Nat) := do
  return compileAst (← Parser.parse pattern)

end Cel.Regex

/-- The frontend and runtime share this parser. Certificates establish
admission for literal patterns by kernel reduction, including under CEL
negation where a failed parse must never count as a negative match. -/
def Cel.Regex.accepts (pattern : String) : Bool :=
  (Cel.Regex.Parser.parse pattern).isOk

def Cel.regexMatchChecked (s : String) (re : String) : Except String Bool := do
  let (prog, entry) ← Cel.Regex.compile re
  pure (Cel.Regex.search prog entry s)

/-- Boolean CEL `matches` used by generated validation predicates.
The Lean generator rejects dynamic patterns and checks literal patterns
with `Cel.Regex.accepts`. Certificates check acceptance again in the kernel.
Invalid patterns match nothing here. Direct callers with an untrusted pattern
should use `Cel.regexMatchChecked` to distinguish a parse error from `false`. -/
def Cel.regexMatch (s : String) (re : String) : Bool :=
  match Cel.regexMatchChecked s re with
  | .ok matched => matched
  | .error _ => false
