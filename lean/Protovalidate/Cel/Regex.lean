module

/-!
A small regular-expression engine backing CEL `matches` (`Cel.regexMatch`).

Scope: the RE2 subset that validation patterns use — literals, `.`, character
classes with ranges/negation/Perl classes (`\d \w \s` and complements),
escapes (`\n \t \r \f \v \xHH \x{...}` and escaped punctuation), anchors
`^`/`$` (whole-text), alternation, (non-)capturing groups, and quantifiers
`* + ? {n} {n,} {n,m}` (greediness is irrelevant for match existence).
Unsupported RE2 features (backreferences don't exist in RE2; `(?i)` flags,
`\b`, named classes) are parse errors.

Semantics: unanchored search (protovalidate's `matches` is RE2
`PartialMatch`), decided by a Pike-style NFA simulation — no backtracking, so
matching is linear in `|input| × |program|` and total.
-/

/- The class parser matches on a `do`-bound tail and relies on the match
   refining that tail in the surrounding suffix proofs. -/
set_option backward.do.legacy true

@[expose] public section

namespace Cel.Regex

/-- Inclusive code point intervals, including gaps left by negated classes. -/
abbrev Ranges := List (Nat × Nat)

def Ranges.test (rs : Ranges) (c : Char) : Bool :=
  rs.any fun (lo, hi) => lo ≤ c.toNat && c.toNat ≤ hi

/-- Generated certificates reduce the parser with `decide +kernel`.
Use a single decreasing length for merging, since the kernel cannot
reduce the lexicographic recursion in `List.merge` on Lean 4.35. -/
def Ranges.merge (a b : Ranges) : Ranges :=
  match a, b with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: Ranges.merge xs (y :: ys)
    else y :: Ranges.merge (x :: xs) ys
termination_by a.length + b.length

def Ranges.sorted (rs : Ranges) : Ranges :=
  if h : rs.length < 2 then rs
  else
    let mid := rs.length / 2
    Ranges.merge (Ranges.sorted (rs.take mid)) (Ranges.sorted (rs.drop mid))
termination_by rs.length
decreasing_by all_goals simp; omega

def Ranges.complement (rs : Ranges) : Ranges := Id.run do
  let mut next := 0
  let mut gaps := []
  for (lo, hi) in rs.sorted do
    if next < lo then gaps := (next, lo - 1) :: gaps
    next := max next (hi + 1)
  if next ≤ 0x10ffff then gaps := (next, 0x10ffff) :: gaps
  return gaps

inductive Ast where
  | epsilon
  | literal (c : Char)
  | char (p : Char → Bool)
  | bracket (rs : Ranges)
  | group (a : Ast)
  | capture (a : Ast)
  | concat (a b : Ast)
  | alt (a b : Ast)
  | repeatCount (a : Ast) (lo : Nat) (hi : Option Nat)
  | assertStart
  | assertEnd

/-- Compiled instruction; `next` fields are absolute program indices. -/
inductive Inst where
  | char (p : Char → Bool) (next : Nat)
  | split (a b : Nat)
  | assertStart (next : Nat)
  | assertEnd (next : Nat)
  | done
deriving Inhabited

abbrev Prog := Array Inst

/-! ## Pattern parser -/

namespace Parser

def charLE (a b : Char) : Bool := decide (a ≤ b)

def digits : Ranges := [('0'.toNat, '9'.toNat)]
def words : Ranges := digits ++ [('A'.toNat, 'Z'.toNat), (95, 95), ('a'.toNat, 'z'.toNat)]
/-- RE2 \s excludes vertical tab. -/
def spaces : Ranges := [(9, 10), (12, 13), (32, 32)]

def digitP := digits.test
def wordP := words.test
def spaceP := spaces.test

def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hexChar? (ds : List Char) : Option Char := do
  guard (!ds.isEmpty)
  let n ← ds.foldlM (fun acc c => (hexVal? c).map (acc * 16 + ·)) 0
  if n.isValidChar then some (Char.ofNat n) else none

/-- An escape denotes either a concrete character (usable in ranges) or a
character-class predicate. -/
inductive Esc where
  | char (c : Char)
  | pred (rs : Ranges)

/- A successful parser result carries the fact that its unconsumed input is a
suffix of the input it was given.  `Progress` additionally records strict
consumption.  These witnesses are erased at runtime, but make every recursive
call below visibly well-founded without an arbitrary fuel limit. -/
structure Parsed (α : Type) (input : List Char) where
  value : α
  rest : List Char
  suffix : rest <:+ input

structure Progress (α : Type) (input : List Char) extends Parsed α input where
  shorter : rest.length < input.length

theorem suffixRefl (xs : List Char) : xs <:+ xs := ⟨[], rfl⟩
theorem suffixTail (x : Char) (xs : List Char) : xs <:+ x :: xs := ⟨[x], rfl⟩

def Parsed.toPair (p : Parsed α input) : α × List Char := (p.value, p.rest)

def Parsed.weaken (p : Parsed α middle) (h : middle <:+ input) : Parsed α input :=
  { value := p.value, rest := p.rest, suffix := p.suffix.trans h }

def Progress.thenParsed (p : Progress α input) (q : Parsed β p.rest) :
    Progress β input :=
  { value := q.value
    rest := q.rest
    suffix := q.suffix.trans p.suffix
    shorter := Nat.lt_of_le_of_lt q.suffix.length_le p.shorter }

def dropNonGreedy : (cs : List Char) → Parsed Unit cs
  | '?' :: rest => { value := (), rest, suffix := suffixTail '?' rest }
  | rest => { value := (), rest, suffix := suffixRefl rest }

def stripClassNegation : (cs : List Char) → Parsed Bool cs
  | '^' :: rest => { value := true, rest, suffix := suffixTail '^' rest }
  | rest => { value := false, rest, suffix := suffixRefl rest }

def escapeCore : (cs : List Char) → Except String (Parsed Esc cs)
  | [] => .error "trailing backslash"
  | 'd' :: rest => .ok { value := .pred digits, rest, suffix := suffixTail 'd' rest }
  | 'D' :: rest => .ok { value := .pred digits.complement, rest, suffix := suffixTail 'D' rest }
  | 'w' :: rest => .ok { value := .pred words, rest, suffix := suffixTail 'w' rest }
  | 'W' :: rest => .ok { value := .pred words.complement, rest, suffix := suffixTail 'W' rest }
  | 's' :: rest => .ok { value := .pred spaces, rest, suffix := suffixTail 's' rest }
  | 'S' :: rest => .ok { value := .pred spaces.complement, rest, suffix := suffixTail 'S' rest }
  | 'n' :: rest => .ok { value := .char '\n', rest, suffix := suffixTail 'n' rest }
  | 't' :: rest => .ok { value := .char '\t', rest, suffix := suffixTail 't' rest }
  | 'r' :: rest => .ok { value := .char '\r', rest, suffix := suffixTail 'r' rest }
  | 'f' :: rest => .ok { value := .char '\x0c', rest, suffix := suffixTail 'f' rest }
  | 'v' :: rest => .ok { value := .char '\x0b', rest, suffix := suffixTail 'v' rest }
  | 'a' :: rest => .ok { value := .char '\x07', rest, suffix := suffixTail 'a' rest }
  | '0' :: rest =>
      if rest.head?.any Char.isDigit then .error "unsupported octal escape"
      else .ok { value := .char '\x00', rest, suffix := suffixTail '0' rest }
  | 'x' :: rest =>
      match rest with
      | '{' :: more =>
        let ds := more.takeWhile (· != '}')
        match hdrop : more.drop ds.length with
        | '}' :: after =>
          match hexChar? ds with
          | some ch =>
            have h₁ : after <:+ more.drop ds.length := by
              rw [hdrop]
              exact suffixTail '}' after
            have h₂ : more.drop ds.length <:+ more := List.drop_suffix _ _
            .ok {
              value := .char ch
              rest := after
              suffix := h₁.trans (h₂.trans ((suffixTail '{' more).trans
                (suffixTail 'x' ('{' :: more))))
            }
          | none => .error "invalid \\x{...} escape"
        | _ => .error "unterminated \\x{...} escape"
      | h1 :: h2 :: after =>
        match hexChar? [h1, h2] with
        | some ch => .ok {
            value := .char ch
            rest := after
            suffix := (suffixTail h2 after).trans
              ((suffixTail h1 (h2 :: after)).trans (suffixTail 'x' (h1 :: h2 :: after)))
          }
        | none => .error "invalid \\xHH escape"
      | _ => .error "truncated \\x escape"
  | c :: rest =>
      if c.toNat ≥ 128 || c.isAlphanum then .error s!"unsupported escape \\{c}"
      else .ok { value := .char c, rest, suffix := suffixTail c rest }

def escape (cs : List Char) : Except String (Esc × List Char) :=
  (escapeCore cs).map Parsed.toPair

def point (c : Char) := (c.toNat, c.toNat)

/-- Items of a character class; `first` admits `]` as a literal. -/
def classItemsCore : (cs : List Char) → (first : Bool) →
    (acc : Ranges) → Except String (Parsed (Ranges) cs)
  | [], _, _ => .error "unterminated character class"
  | '[' :: ':' :: _, _, _ => .error "unsupported POSIX named class"
  | ']' :: rest, first, acc => do
    if first then
      if rest.head? == some '-' && rest[1]?.any (· != ']') then
        throw "unsupported ']' as range start"
      have hlt : rest.length < (']' :: rest).length := by simp
      let p ← classItemsCore rest false (point ']' :: acc)
      pure (p.weaken (suffixTail ']' rest))
    else
      .ok { value := acc, rest, suffix := suffixTail ']' rest }
  | '\\' :: esc, _, acc => do
    let e ← escapeCore esc
    match e.value with
    | .pred p =>
      have hlt : e.rest.length < ('\\' :: esc).length :=
        Nat.lt_of_le_of_lt e.suffix.length_le (by simp)
      let q ← classItemsCore e.rest false (p ++ acc)
      pure (q.weaken (e.suffix.trans (suffixTail '\\' esc)))
    | .char lo =>
      match hrest : e.rest with
      | '-' :: ']' :: rest =>
        have hlt : (']' :: rest).length < ('\\' :: esc).length := by
          have he := e.suffix.length_le
          simp only [List.length_cons] at he ⊢
          simp only [hrest, List.length_cons] at he
          omega
        let q ← classItemsCore (']' :: rest) false (point '-' :: point lo :: acc)
        have hs : ']' :: rest <:+ e.rest := by rw [hrest]; exact suffixTail '-' (']' :: rest)
        pure (q.weaken (hs.trans (e.suffix.trans (suffixTail '\\' esc))))
      | '-' :: '\\' :: esc2 =>
        let hi ← escapeCore esc2
        match hi.value with
        | .char ch =>
          if ch < lo then throw "invalid range"
          have hs : esc2 <:+ e.rest := by
            rw [hrest]
            exact (suffixTail '\\' esc2).trans (suffixTail '-' ('\\' :: esc2))
          have hlt : hi.rest.length < ('\\' :: esc).length := by
            have he := e.suffix.length_le
            have hh := hi.suffix.length_le
            have hslen := hs.length_le
            simp only [List.length_cons] at he hslen ⊢
            omega
          let q ← classItemsCore hi.rest false
            ((lo.toNat, ch.toNat) :: acc)
          pure (q.weaken (hi.suffix.trans (hs.trans (e.suffix.trans (suffixTail '\\' esc)))))
        | .pred _ => .error "invalid range endpoint"
      | '-' :: hi :: rest =>
        if hi < lo then throw "invalid range"
        have hlt : rest.length < ('\\' :: esc).length := by
          have he := e.suffix.length_le
          simp only [hrest, List.length_cons] at he
          simp only [List.length_cons]
          omega
        let q ← classItemsCore rest false ((lo.toNat, hi.toNat) :: acc)
        have hs : rest <:+ e.rest := by
          rw [hrest]
          exact (suffixTail hi rest).trans (suffixTail '-' (hi :: rest))
        pure (q.weaken (hs.trans (e.suffix.trans (suffixTail '\\' esc))))
      | _ =>
        have hlt : e.rest.length < ('\\' :: esc).length :=
          Nat.lt_of_le_of_lt e.suffix.length_le (by simp)
        let q ← classItemsCore e.rest false (point lo :: acc)
        pure (q.weaken (e.suffix.trans (suffixTail '\\' esc)))
  | lo :: rest, _, acc => do
    match rest with
    | '-' :: ']' :: tail =>
      have hlt : (']' :: tail).length < (lo :: '-' :: ']' :: tail).length := by simp
      let q ← classItemsCore (']' :: tail) false (point '-' :: point lo :: acc)
      pure (q.weaken ((suffixTail '-' (']' :: tail)).trans
        (suffixTail lo ('-' :: ']' :: tail))))
    | '-' :: '\\' :: esc =>
      let hi ← escapeCore esc
      match hi.value with
      | .char ch =>
        if ch < lo then throw "invalid range"
        have hlt : hi.rest.length < (lo :: '-' :: '\\' :: esc).length := by
          have hh := hi.suffix.length_le
          simp only [List.length_cons] at hh ⊢
          omega
        let q ← classItemsCore hi.rest false
          ((lo.toNat, ch.toNat) :: acc)
        pure (q.weaken (hi.suffix.trans
          ((suffixTail '\\' esc).trans ((suffixTail '-' ('\\' :: esc)).trans
            (suffixTail lo ('-' :: '\\' :: esc))))))
      | .pred _ => .error "invalid range endpoint"
    | '-' :: hi :: tail =>
      if hi < lo then throw "invalid range"
      have hlt : tail.length < (lo :: '-' :: hi :: tail).length := by
        simp only [List.length_cons]
        omega
      let q ← classItemsCore tail false ((lo.toNat, hi.toNat) :: acc)
      pure (q.weaken ((suffixTail hi tail).trans
        ((suffixTail '-' (hi :: tail)).trans (suffixTail lo ('-' :: hi :: tail)))))
    | other =>
      have hlt : other.length < (lo :: other).length := by simp
      let q ← classItemsCore other false (point lo :: acc)
      pure (q.weaken (suffixTail lo other))
  termination_by cs _ _ => cs.length
  decreasing_by all_goals assumption

def classItems (cs : List Char) (first : Bool) (acc : List (Char → Bool)) :
    Except String (List (Char → Bool) × List Char) :=
  (classItemsCore cs first []).map fun p =>
    (p.value.map (fun r => Ranges.test [r]) ++ acc, p.rest)

/-- After a literal class element: either the low end of a range or a lone
character. -/
def classRange (lo : Char) (cs : List Char) (acc : List (Char → Bool)) :
    Except String (List (Char → Bool) × List Char) := do
  match cs with
  | '-' :: ']' :: rest =>
    classItems (']' :: rest) false ((· == '-') :: (· == lo) :: acc)
  | '-' :: '\\' :: esc =>
    match ← escape esc with
    | (.char hi, r) =>
      if hi < lo then throw "invalid range"
      classItems r false ((fun ch => charLE lo ch && charLE ch hi) :: acc)
    | (.pred _, _) => .error "invalid range endpoint"
  | '-' :: hi :: rest =>
    if hi < lo then throw "invalid range"
    classItems rest false ((fun ch => charLE lo ch && charLE ch hi) :: acc)
  | _ => classItems cs false ((· == lo) :: acc)

/-- Keep the intervals until we know whether Go can turn this class
into a literal. This also handles duplicate entries, ranges and negation. -/
def parseClassCore (cs : List Char) : Except String (Parsed Ranges cs) := do
  let head := stripClassNegation cs
  let items ← classItemsCore head.rest true []
  .ok {
    value := if head.value then items.value.complement else items.value
    rest := items.rest
    suffix := items.suffix.trans head.suffix
  }

def parseClass (cs : List Char) : Except String ((Char → Bool) × List Char) :=
  (parseClassCore cs).map fun p => (p.value.test, p.rest)

def maxRepeatBound := 512
def maxHeight := 1000
def maxSize := 3355443 -- Go 1.25.5 regexp/syntax: (128 << 20) / 40
def maxRunes := 33554432 -- (128 << 20) / 4, independently of instruction size

/-- Go's regexp/syntax counts leaves as one level, flattens concatenation
and alternation, and merges literal runs and single-character alternatives.
Counting our binary VM tree directly would reject long flat patterns. -/
inductive Kind where
  | atom | literal | literals | charClass | concat | alt
  deriving BEq

/-- Go 1.25.5's parser.reuse clears cached heights but retains cached
sizes. Factoring can reuse a node without refreshing its size before
calculating the parent. Bound this separately from the original AST. -/
structure Cache where
  cost : Nat := 1
  scale : Nat := 1
  duplicates : Nat := 0
  counted : Bool := false

structure Shape where
  kind : Kind
  size : Nat := 1
  runes : Nat := 0     -- cumulative charges inside this expression
  rootRunes : Nat := 0 -- upper bound on len(re.Rune) when pushed again
  cache : Cache := {}
  level : Nat := 1
  width : Nat := 1
  steps : Nat := 0
  first : Nat := 0
  members : Option (List Nat) := none
  plain : List Nat := []
  folded : List Nat := []
  mixed : Bool := false

/-- Go flattens alternations after merging adjacent classes, so even
distinct source initials can become identical prefixes. Width counts atoms
on a branch, looking through non-capturing groups. Flattening preserves
that bound and class merging can only decrease it. Each recursive prefix
extraction consumes at least one atom and adds at most one concat and one
suffix alternation. An empty suffix cannot be extracted again. -/
def Shape.height (s : Shape) : Nat :=
  match s.kind with
  | .concat => s.level + 1
  | .alt => s.level + 1 + 2 * s.steps
  | _ => s.level

def Shape.under (s : Shape) (op : Kind) : Nat :=
  if s.kind == op then s.level else s.height

def Shape.literal (s : Shape) : Bool := s.kind matches .literal | .literals
def Shape.single (s : Shape) : Bool := s.kind matches .literal | .charClass

/-- Go 1.25.5 charges len(re.Rune) on every parser.push. A bar ends
one concatenation. At ')' and EOF the parser finishes the last branch
and pushes the collapsed alternation. The binary .alt nodes below have
already charged each branch once, including the last one. -/
def Shape.branchRunes (s : Shape) (a : Ast) : Nat :=
  if a matches .alt .. then s.runes else s.runes + s.rootRunes

def Shape.closeRunes (s : Shape) (a : Ast) : Nat :=
  s.branchRunes a + s.rootRunes

/-- Only a run of literals can give a multi-atom concatenation a nonempty
Rune slice. Singletons and simple-fold pairs may become literals on push. -/
def Shape.mayBeLiteral (s : Shape) : Bool :=
  s.literal || (s.kind == .concat && s.rootRunes > 0) ||
    (s.kind == .charClass && (!s.plain.isEmpty || !s.folded.isEmpty))

/-- In a merged class, each literal contributes a pair of endpoints.
A folded literal may contribute two pairs. Merging can only shrink this. -/
def Shape.classRunes (s : Shape) : Nat :=
  if s.kind == .literal then 2
  else if !s.folded.isEmpty then max 4 s.rootRunes
  else s.rootRunes

/-- Go cleans a bracket before charging two endpoints per disjoint range. -/
def bracketRunes (rs : Ranges) : Nat := Id.run do
  let mut n := 0
  let mut next := 0
  for (lo, hi) in rs.sorted do
    if n == 0 || next < lo then n := n + 2
    next := max next (hi + 1)
  return n

/-- Only singletons and two-member simple-fold cycles become literals.
Conservatively allow for any non-ASCII pair without duplicating the Go
Unicode tables. The lower code point is the one stored by Go. -/
def classShape (members : Option (List Nat)) : Shape :=
  let s : Shape := { kind := .charClass, members }
  match members with
  | some [c] => { s with plain := [c] }
  | some [a, b] =>
    let lo := min a b
    let hi := max a b
    if hi > 127 || ('A'.toNat ≤ lo && lo ≤ 'Z'.toNat && hi == lo + 32) then
      { s with folded := [lo] }
    else s
  | _ => s

def smallClass (rs : Ranges) : Option (List Nat) := do
  let mut members := []
  for (lo, hi) in rs do
    guard (hi ≤ lo + 1)
    members := (lo :: hi :: members).eraseDups
    guard (members.length ≤ 2)
  return members

/-- Go's regexp/syntax.calcSize on the original tree, before common-prefix
factoring or class merging can save instructions. Even an empty expression
costs one instruction. Go checks the body before an enclosing {0} can erase it. -/
def repeatSize (size lo : Nat) (hi : Option Nat) : Nat :=
  if size > maxSize then size else
  match hi with
  | none => if lo == 0 then size + 2 else lo * size + 1
  | some n => max 1 (n * size + (n - lo))

/-- One common-prefix extraction can allocate a prefix, suffix and concat
before Go checks the new parent. Each such node can carry an earlier size.
Each extraction consumes a duplicate atom, and merging two branches loses
at most their smaller width. Single-character branches merge directly. -/
def Cache.join (l r : Cache) (duplicateWidth : Nat := 0) : Cache :=
  { cost := l.cost + r.cost + (if duplicateWidth == 0 then 0 else 1)
    scale := min (maxSize + 1) (l.scale * r.scale)
    duplicates := if duplicateWidth == 0 then 0 else l.duplicates + r.duplicates + duplicateWidth
    counted := l.counted || r.counted }

/-- Go factors all sibling alternatives together at group close. Disjoint
literal prefixes need no extraction. Counts after this point cannot have
enabled the size cache yet. -/
def Shape.closeCache (s : Shape) (started : Bool) : Cache :=
  let c := s.cache
  if s.steps > 0 && (started || c.counted) then
    { c with scale := min (maxSize + 1) (c.scale * (1 + 3 * c.duplicates)), duplicates := 0 }
  else c

/-- Repetition of a potentially factored body can multiply any inherited
size. Other counts multiply only their own body. Keep earlier costs even
when a subsequent {0} drops the body. -/
def Cache.repeatCount (c : Cache) (lo : Nat) (hi : Option Nat) : Cache :=
  let copies := max 1 (hi.getD lo)
  let counted := c.counted || copies > 1
  if c.scale == 1 then { cost := max c.cost (repeatSize c.cost lo hi), counted }
  else
    { counted
      cost := c.cost + (repeatSize 1 lo hi - copies)
      scale := min (maxSize + 1) (c.scale * copies) }

def wrapShape (a : Shape) (fixed : Bool) (size : Nat) : Shape :=
  -- Repeats and captures have no Rune slice. Counts never copy rune storage.
  let s : Shape := { kind := .atom, size, runes := a.runes, level := a.height + 1, mixed := a.mixed }
  if fixed && a.single then { s with plain := a.plain, folded := a.folded } else s

def shapeWithCache (literalBound : Nat) (started : Bool) : Ast → Shape
  | .literal c =>
    { kind := .literal, runes := 1, rootRunes := 1, first := c.toNat,
      members := some [c.toNat], plain := [c.toNat] }
  | .char _ => { kind := .charClass }
  | .bracket rs =>
    let n := bracketRunes rs
    let s := { classShape (smallClass rs) with runes := n, rootRunes := n }
    if started && s.members.isSome then { s with cache := { cost := literalBound } } else s
  | .group a =>
    let s := shapeWithCache literalBound started a
    -- A non-capturing right parenthesis pushes the body itself once more.
    { s with runes := s.closeRunes a + s.rootRunes, cache := s.closeCache started }
  | .capture a =>
    let s := shapeWithCache literalBound started a
    let c := s.closeCache started
    { wrapShape s false (s.size + 2) with
      runes := s.closeRunes a, cache := { c with cost := c.cost + 2, duplicates := 0 } }
  | .repeatCount a lo hi =>
    let s := shapeWithCache literalBound started a
    { wrapShape s (hi == some lo) (repeatSize s.size lo hi) with cache := s.cache.repeatCount lo hi }
  | .concat a b =>
    let l := shapeWithCache literalBound started a
    let r := shapeWithCache literalBound (started || l.cache.counted) b
    { kind := if l.literal && r.literal then .literals else .concat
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
  | .alt a b =>
    let l := shapeWithCache literalBound started a
    let r := shapeWithCache literalBound (started || l.cache.counted) b
    let size := l.size + r.size + 1
    let runes := l.branchRunes a + r.branchRunes b
    if l.single && r.single then
      let s := classShape (do
        let members := ((← l.members) ++ (← r.members)).eraseDups
        guard (members.length ≤ 2)
        return members)
      { s with
        size, runes, rootRunes := l.classRunes + r.classRunes
        cache := { cost := l.cache.cost + r.cache.cost + 1 } }
    else
      let width := max l.width r.width
      -- Two literal runs have at most one common prefix. Keep their full
      -- width for any enclosing alternation that flattens this one.
      let steps := if l.literal && r.literal then (if l.first == r.first then 1 else 0) else width
      -- Go 1.25.5 factor round two compares literals without FoldCase.
      -- Consider suffixes exposed by previous rounds and fixed repeats too.
      { kind := .alt
        cache := l.cache.join r.cache (min l.width r.width)
        level := max (l.under .alt) (r.under .alt)
        size, runes, width, steps
        plain := l.plain ++ r.plain
        folded := l.folded ++ r.folded
        mixed := l.mixed || r.mixed || l.folded.any r.plain.contains || r.folded.any l.plain.contains }
  | _ => { kind := .atom }

def shape := shapeWithCache 1 false

/-- RE2's parseInt rejects leading zeros. Keep a sentinel just above the
subset limit until we know whether the braces form a complete quantifier. -/
def count? (cs : List Char) : Option (Parsed Nat cs) := do
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty || (ds matches '0' :: _ :: _) then none else
  let value := ds.foldl (fun acc c => min (maxRepeatBound + 1) (acc * 10 + (c.toNat - 48))) 0
  some { value, rest := cs.drop ds.length, suffix := List.drop_suffix _ _ }

abbrev Bounds := Nat × Option Nat

/-- Only a complete {n}, {n,} or {n,m} consumes the opening brace. -/
def bounds? (cs : List Char) : Option (Parsed Bounds cs) := do
  let lo ← count? cs
  match h : lo.rest with
  | '}' :: rest =>
    have hs : rest <:+ lo.rest := by rw [h]; exact suffixTail '}' rest
    some { value := (lo.value, some lo.value), rest, suffix := hs.trans lo.suffix }
  | ',' :: '}' :: rest =>
    have hs : rest <:+ lo.rest := by rw [h]; exact ⟨[',', '}'], rfl⟩
    some { value := (lo.value, none), rest, suffix := hs.trans lo.suffix }
  | ',' :: more =>
    let hi ← count? more
    match h' : hi.rest with
    | '}' :: rest =>
      have hs : more <:+ lo.rest := by rw [h]; exact suffixTail ',' more
      have ht : rest <:+ hi.rest := by rw [h']; exact suffixTail '}' rest
      some {
        value := (lo.value, some hi.value)
        rest
        suffix := ht.trans (hi.suffix.trans (hs.trans lo.suffix))
      }
    | _ => none
  | _ => none

def quantifier? : (cs : List Char) → Option (Parsed Bounds cs)
  | '*' :: rest => some { value := (0, none), rest, suffix := suffixTail '*' rest }
  | '+' :: rest => some { value := (1, none), rest, suffix := suffixTail '+' rest }
  | '?' :: rest => some { value := (0, some 1), rest, suffix := suffixTail '?' rest }
  | '{' :: rest => (bounds? rest).map (·.weaken (suffixTail '{' rest))
  | _ => none

/-- RE2 also bounds the product of nested counts. An open upper bound
uses its minimum count and still visits the body, even for a star. A zero
upper bound skips the body without cancelling any enclosing counts. -/
def copies : Ast → Nat
  | .capture a | .group a => copies a
  | .concat a b | .alt a b => max (copies a) (copies b)
  | .repeatCount a lo hi => if hi == some 0 then 1 else hi.getD (max 1 lo) * copies a
  | _ => 1

def quantifyCore (a : Ast) (cs : List Char) : Except String (Parsed Ast cs) := do
  let some q := quantifier? cs
    | return { value := a, rest := cs, suffix := suffixRefl cs }
  let (lo, hi) := q.value
  let bound := hi.getD lo
  if bound < lo || bound > maxRepeatBound then throw "invalid repetition bounds"
  if bound > 1 && bound * copies a > 1000 then throw "nested repetition too large"
  let ng := dropNonGreedy q.rest
  if (quantifier? ng.rest).isSome then throw "stacked quantifiers"
  return { value := .repeatCount a lo hi, rest := ng.rest, suffix := ng.suffix.trans q.suffix }

def quantify (a : Ast) (cs : List Char) : Except String (Ast × List Char) :=
  (quantifyCore a cs).map Parsed.toPair

mutual

def parseAltCore (captures : Nat) (cs : List Char) : Except String (Parsed Ast cs) := do
  let p ← parseConcatCore captures cs
  match hrest : p.rest with
  | '|' :: rest =>
    have hlt : 4 * rest.length + 3 < 4 * cs.length + 3 := by
      have hp := p.suffix.length_le
      simp only [hrest, List.length_cons] at hp
      omega
    let q ← parseAltCore captures rest
    have hs : rest <:+ p.rest := by rw [hrest]; exact suffixTail '|' rest
    .ok {
      value := .alt p.value q.value
      rest := q.rest
      suffix := q.suffix.trans (hs.trans p.suffix)
    }
  | _ => .ok p
  termination_by 4 * cs.length + 3
  decreasing_by all_goals first | assumption | omega

def parseConcatCore (captures : Nat) : (cs : List Char) → Except String (Parsed Ast cs)
  | [] => .ok { value := .epsilon, rest := [], suffix := suffixRefl [] }
  | '|' :: rest => .ok {
      value := .epsilon, rest := '|' :: rest, suffix := suffixRefl ('|' :: rest) }
  | ')' :: rest => .ok {
      value := .epsilon, rest := ')' :: rest, suffix := suffixRefl (')' :: rest) }
  | cs => do
    let p ← parseRepeatCore captures cs
    have hlt : 4 * p.rest.length + 2 < 4 * cs.length + 2 := by
      have hp := p.shorter
      omega
    let q ← parseConcatCore captures p.rest
    .ok {
      value := match p.rest with
        | [] | '|' :: _ | ')' :: _ => p.value
        | _ => .concat p.value q.value
      rest := q.rest
      suffix := q.suffix.trans p.suffix
    }
  termination_by cs => 4 * cs.length + 2
  decreasing_by all_goals first | assumption | omega

def parseRepeatCore (captures : Nat) (cs : List Char) : Except String (Progress Ast cs) := do
  let p ← parseAtomCore captures cs
  let q ← quantifyCore p.value p.rest
  pure (p.thenParsed q)
  termination_by 4 * cs.length + 1
  decreasing_by all_goals omega

def parseAtomCore (captures : Nat) : (cs : List Char) → Except String (Progress Ast cs)
  | [] => .error "expected atom"
  | '(' :: rest => do
    let group ← (match rest with
      | '?' :: ':' :: r => pure {
          value := false, rest := r,
          suffix := (suffixTail ':' r).trans (suffixTail '?' (':' :: r))
        }
      | '?' :: _ => .error "unsupported (?...) group"
      | r => pure { value := true, rest := r, suffix := suffixRefl r } :
        Except String (Parsed Bool rest))
    -- Stop before descending an arbitrarily deep chain of captures.
    let depth := if group.value then captures + 1 else captures
    if depth ≥ maxHeight then throw "expression nests too deeply"
    have hlt : 4 * group.rest.length + 3 < 4 * ('(' :: rest).length := by
      have hg := group.suffix.length_le
      simp only [List.length_cons]
      omega
    let p ← parseAltCore depth group.rest
    match hclose : p.rest with
    | ')' :: r2 =>
      have hs : r2 <:+ p.rest := by rw [hclose]; exact suffixTail ')' r2
      have hall : r2 <:+ '(' :: rest :=
        hs.trans (p.suffix.trans (group.suffix.trans (suffixTail '(' rest)))
      .ok {
        value := if group.value then .capture p.value else .group p.value
        rest := r2
        suffix := hall
        shorter := by
          have := (hs.trans (p.suffix.trans group.suffix)).length_le
          simp only [List.length_cons]
          omega
      }
    | _ => .error "unterminated group"
  | '[' :: rest => do
    let p ← parseClassCore rest
    .ok {
      value := .bracket p.value
      rest := p.rest
      suffix := p.suffix.trans (suffixTail '[' rest)
      shorter := Nat.lt_of_le_of_lt p.suffix.length_le (by simp)
    }
  | '\\' :: rest => do
    let p ← escapeCore rest
    .ok {
      value := match p.value with | .char ch => .literal ch | .pred rs => .bracket rs
      rest := p.rest
      suffix := p.suffix.trans (suffixTail '\\' rest)
      shorter := Nat.lt_of_le_of_lt p.suffix.length_le (by simp)
    }
  | '.' :: rest => .ok {
      value := .char (· != '\n'), rest, suffix := suffixTail '.' rest, shorter := by simp }
  | '^' :: rest => .ok {
      value := .assertStart, rest, suffix := suffixTail '^' rest, shorter := by simp }
  | '$' :: rest => .ok {
      value := .assertEnd, rest, suffix := suffixTail '$' rest, shorter := by simp }
  | c :: rest =>
    if (quantifier? (c :: rest)).isSome then .error "quantifier without operand"
    else .ok {
      value := .literal c, rest, suffix := suffixTail c rest, shorter := by simp }
  termination_by cs => 4 * cs.length
  decreasing_by all_goals first | assumption | omega

end

def parseAlt (cs : List Char) : Except String (Ast × List Char) :=
  (parseAltCore 0 cs).map Parsed.toPair

def parseConcat (cs : List Char) : Except String (Ast × List Char) :=
  (parseConcatCore 0 cs).map Parsed.toPair

def parseRepeat (cs : List Char) : Except String (Ast × List Char) :=
  (parseRepeatCore 0 cs).map fun p => (p.value, p.rest)

def parseAtom (cs : List Char) : Except String (Ast × List Char) :=
  (parseAtomCore 0 cs).map fun p => (p.value, p.rest)

/-- Keep the adjacency test reducible by `decide` in literal certificates. -/
def groupBeforeClass : List Char → Bool
  | ')' :: '[' :: _ => true
  | _ :: rest => groupBeforeClass rest
  | [] => false

def parse (pattern : String) : Except String Ast := do
  let chars := pattern.toList
  let (a, rest) ← parseAlt chars
  if !rest.isEmpty then throw "unexpected ')'"
  -- Go's maybeConcat can overwrite a group literal with a singleton
  -- bracket (or fold pair), leaving the prior literal length cached.
  let groupClass := groupBeforeClass chars
  -- Without counted repetitions Go starts caching only at maxSize node
  -- allocations. Even allowing for groups, pseudo-operators and factoring,
  -- there are fewer than 16 allocations per source character.
  let length := chars.length
  let started := decide (length + 1 ≥ maxSize / 16)
  let s := shapeWithCache (if groupClass then length else 1) started a
  -- Charges are monotone, so this also bounds every intermediate checkLimits.
  if s.closeRunes a > maxRunes then throw "expression has too many runes"
  if s.mixed then throw "alternation may factor case-sensitive and folded literals together"
  if s.height > maxHeight then throw "expression nests too deeply"
  if s.size > maxSize then throw "expression too large"
  let cache := s.closeCache started
  if (cache.scale > 1 || groupClass) && cache.cost * cache.scale > maxSize then
    throw "cached expression too large"
  return a

end Parser

/-! ## Compiler -/

def emit (i : Inst) : StateM Prog Nat := fun prog =>
  (prog.size, prog.push i)

def patch (idx : Nat) (i : Inst) : StateM Prog Unit := fun prog =>
  ((), prog.set! idx i)

def compileNode : Ast → Nat → StateM Prog Nat
  | .epsilon, next => pure next
  | .literal c, next => emit (.char (· == c) next)
  | .char p, next => emit (.char p next)
  | .bracket rs, next => emit (.char rs.test next)
  | .capture a, next | .group a, next => compileNode a next
  | .concat a b, next => do
    let eb ← compileNode b next
    compileNode a eb
  | .alt a b, next => do
    let ea ← compileNode a next
    let eb ← compileNode b next
    emit (.split ea eb)
  | .repeatCount a lo hi, next => do
    let mut pc := next
    let mut required := lo
    match hi with
    | some limit =>
      -- Each optional copy either consumes the body or exits the chain.
      for _ in [lo:limit] do
        let body ← compileNode a pc
        pc ← emit (.split body next)
    | none =>
      -- Share one body between the final required copy and the loop.
      let loop ← emit (.split 0 0)
      let body ← compileNode a loop
      patch loop (.split body next)
      pc := if lo == 0 then loop else body
      required := lo - 1
    for _ in [:required] do
      pc ← compileNode a pc
    pure pc
  | .assertStart, next => emit (.assertStart next)
  | .assertEnd, next => emit (.assertEnd next)

def compileAst (a : Ast) : Prog × Nat :=
  let (entry, prog) := (do
    let d ← emit .done
    compileNode a d : StateM Prog Nat).run #[]
  (prog, entry)

def compile (pattern : String) : Except String (Prog × Nat) := do
  return compileAst (← Parser.parse pattern)

/-! ## Pike VM -/

/-- ε-closure of `pc` into `seen`, evaluating position assertions at `pos`.
Fuel bounds ε-cycles (`(a*)*`); the visited set makes extra fuel harmless. -/
def add (prog : Prog) (pos len : Nat) : Nat → Array Bool → Nat → Array Bool
  | 0, seen, _ => seen
  | fuel + 1, seen, pc =>
    if seen.getD pc true then seen
    else
      let seen := seen.set! pc true
      match prog.getD pc .done with
      | .split a b => add prog pos len fuel (add prog pos len fuel seen a) b
      | .assertStart n => if pos == 0 then add prog pos len fuel seen n else seen
      | .assertEnd n => if pos == len then add prog pos len fuel seen n else seen
      | _ => seen

def hasDone (prog : Prog) (set : Array Bool) : Bool :=
  (List.range prog.size).any fun pc =>
    set.getD pc false && (prog.getD pc (.split 0 0) matches .done)

def emptySet (n : Nat) : Array Bool :=
  (List.range n).foldl (fun a _ => a.push false) (Array.emptyWithCapacity n)

def step (prog : Prog) (entry len : Nat) : List Char → Nat → Array Bool → Bool
  | [], _, _ => false
  | c :: rest, pos, set =>
    let fuel := prog.size + 1
    let stepped := (List.range prog.size).foldl (init := emptySet prog.size) fun acc pc =>
      if set.getD pc false then
        match prog.getD pc .done with
        | .char p n => if p c then add prog (pos + 1) len fuel acc n else acc
        | _ => acc
      else acc
    -- Unanchored search: a fresh attempt may start at every position.
    let stepped := add prog (pos + 1) len fuel stepped entry
    if hasDone prog stepped then true else step prog entry len rest (pos + 1) stepped

def search (prog : Prog) (entry : Nat) (s : String) : Bool :=
  let cs := s.toList
  let len := cs.length
  let fuel := prog.size + 1
  let start := add prog 0 len fuel (emptySet prog.size) entry
  hasDone prog start || step prog entry len cs 0 start

end Cel.Regex

/-- Acceptance check for the supported RE2 subset: `true` iff `pattern` parses
in this engine. Generated code emits a `#guard` checking `Cel.Regex.accepts` for
every literal pattern, so a pattern outside the subset fails the Lean build
instead of silently matching nothing (which would be unsound under negation:
`!matches(...)` would degenerate to `true`). -/
def Cel.Regex.accepts (pattern : String) : Bool :=
  (Cel.Regex.compile pattern).isOk

-- The acceptance check must agree with the engine on representative patterns;
-- the Go generator ports this grammar (celtolean/regexcheck.go) and its tests
-- mirror these expectations.
#guard Cel.Regex.accepts "^[a-z][a-z0-9-]*$"
#guard Cel.Regex.accepts "^(cat|dog)$"
#guard Cel.Regex.accepts "^a{2,3}\\d\\w\\s$"
#guard !Cel.Regex.accepts "(?i)x"
#guard !Cel.Regex.accepts "\\bword"
#guard !Cel.Regex.accepts "(?P<name>a)"
#guard !Cel.Regex.accepts "a{1000}"
#guard !Cel.Regex.accepts "[a-"

-- Generated literal certificates also need kernel reduction of range
-- merging, including in the complement of a multi-range class.
example : Cel.Regex.accepts "^[^a-z_]+$" = true := by decide +kernel

/-- Checked CEL `matches` (RE2 `PartialMatch`): an unanchored search that keeps
an unsupported pattern distinct from a valid pattern with no match. -/
def Cel.regexMatchChecked (s : String) (re : String) : Except String Bool := do
  let (prog, entry) ← Cel.Regex.compile re
  pure (Cel.Regex.search prog entry s)

/-- Boolean CEL `matches` used by generated validation predicates.
Patterns that fail to parse (or use unsupported constructs) match nothing;
literal patterns are rejected at codegen time (Go subset check) and guarded at
Lean compile time (`Cel.Regex.accepts`), while generated dynamic patterns are
rejected outright. Direct callers with an untrusted pattern should use
`Cel.regexMatchChecked` so a parse error cannot be mistaken for `false`. -/
def Cel.regexMatch (s : String) (re : String) : Bool :=
  match Cel.regexMatchChecked s re with
  | .ok matched => matched
  | .error _ => false

#guard match Cel.regexMatchChecked "admin" "^admin$" with
  | .ok true => true
  | _ => false
#guard match Cel.regexMatchChecked "admin" "(?i)admin" with
  | .error _ => true
  | .ok _ => false
