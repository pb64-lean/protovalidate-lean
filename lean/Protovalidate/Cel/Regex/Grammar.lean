module

public import Protovalidate.Cel.Regex

/-! An unambiguous grammar over the lexical primitives for group heads,
range tokens, escapes and counts. The derivations do not use the recursive
parser, instruction compiler, or matching engine. -/

@[expose] public section
namespace Cel.Regex

open Parser

private theorem bind_ok {r : Except String α} {f : α → Except String β}
    (h : (r >>= f) = .ok b) : ∃ x, r = .ok x ∧ f x = .ok b := by
  cases r with
  | ok x => exact ⟨x, rfl, h⟩
  | error => contradiction

/-- A class consists of one or more range tokens and a closing bracket.
A leading closing bracket is itself a literal token. -/
inductive ClassBody : List Char → Bool → List Char → Ranges → Prop where
  | close : ClassBody (']' :: rest) false rest []
  | item (next : c ≠ ']' ∨ first = true) {p : Parsed Ranges cs}
      (read : classItem c cs = .ok p) (tail : ClassBody p.rest false rest rs) :
      ClassBody (c :: cs) first rest (rs ++ p.value)

private theorem ClassBody.complete (d : ClassBody cs first rest rs) (acc : Ranges) :
    ∃ h, classItemsCore cs first acc = .ok ⟨rs ++ acc,rest,h⟩ := by
  induction d generalizing acc with
  | close => rw [classItemsCore]; exact ⟨_,rfl⟩
  | item next read _ ih =>
    rename_i p _
    obtain ⟨h,eq⟩ := ih (p.value ++ acc)
    rw [classItemsCore]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bind, Except.bind, read, eq, List.append_assoc]
    split
    · simp_all
    · exact ⟨h.trans (p.suffix.trans (List.suffix_cons _ _)),rfl⟩

private theorem ClassBody.sound {p : Parsed Ranges cs} (h : classItemsCore cs first acc = .ok p) :
    ∃ rs, ClassBody cs first p.rest rs ∧ p.value = rs ++ acc := by
  induction cs, first, acc using classItemsCore.induct with
  | case1 => rw [classItemsCore] at h; contradiction
  | case2 _ _ _ _ done =>
    rw [classItemsCore, ite_eq_left done] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at done
    obtain ⟨rfl,rfl⟩ := done
    cases h
    exact ⟨[],.close,rfl⟩
  | case3 c cs first acc next ih =>
    rw [classItemsCore, ite_eq_right next] at h
    obtain ⟨tok, read, h⟩ := bind_ok h
    obtain ⟨body, tail, h⟩ := bind_ok h
    cases h
    obtain ⟨rs,cls,same⟩ := ih tok tail
    exact ⟨_,.item (by cases first <;> simp_all) read cls, by simpa [Parsed.weaken] using same⟩

inductive Part where
  | choice | branch | piece | atom

inductive DerivesAt : Nat → Part → List Char → List Char → Ast → Prop where
  | choice (lhs : DerivesAt n .branch cs ('|' :: more) a) (rhs : DerivesAt n .choice more rest b) :
      DerivesAt n .choice cs rest (.alt a b)
  | single (lhs : DerivesAt n .branch cs rest a) (endBar : ∀ xs, rest ≠ '|' :: xs) :
      DerivesAt n .choice cs rest a
  | empty (h : stop cs) : DerivesAt n .branch cs cs .epsilon
  | branch (h : ¬ stop cs) (first : DerivesAt n .piece cs tail a) (more : DerivesAt n .branch tail rest b) :
      DerivesAt n .branch cs rest (if stop tail then a else .concat a b)
  | plain (atom : DerivesAt n .atom cs rest a) (h : quantifier? rest = none) : DerivesAt n .piece cs rest a
  | count (atom : DerivesAt n .atom cs tail a) {q : Parsed Bounds tail} (read : quantifier? tail = some q)
      (order : q.value.1 ≤ q.value.2.getD q.value.1)
      (limit : q.value.2.getD q.value.1 ≤ maxRepeatBound)
      (product : 1 < q.value.2.getD q.value.1 → q.value.2.getD q.value.1 * copies a ≤ 1000)
      (last : quantifier? (dropNonGreedy q.rest).rest = none) :
      DerivesAt n .piece cs (dropNonGreedy q.rest).rest (.repeatCount a q.value.1 q.value.2)
  | group {g : Parsed Bool cs} (head : groupHead cs = .ok g)
      (limit : (if g.value then n+1 else n) < maxHeight)
      (child : DerivesAt (if g.value then n+1 else n) .choice g.rest (')' :: rest) a) :
      DerivesAt n .atom ('(' :: cs) rest (if g.value then .capture a else .group a)
  | bracket (body : ClassBody (stripClassNegation cs).rest true rest rs) :
      DerivesAt n .atom ('[' :: cs) rest
        (.bracket (if (stripClassNegation cs).value then rs.complement else rs))
  | escape {p : Parsed Esc cs} (h : escapeCore cs = .ok p) :
      DerivesAt n .atom ('\\' :: cs) p.rest
        (match p.value with | .char c => .literal c | .pred rs => .bracket rs)
  | dot : DerivesAt n .atom ('.' :: cs) cs (.char (· != '\n'))
  | start : DerivesAt n .atom ('^' :: cs) cs .assertStart
  | finish : DerivesAt n .atom ('$' :: cs) cs .assertEnd
  | literal (h : c ∉ ['(', '[', '\\', '.', '^', '$']) (plain : quantifier? (c :: cs) = none) :
      DerivesAt n .atom (c :: cs) cs (.literal c)

abbrev Derives := DerivesAt 0

private def Reads (n : Nat) (cs rest : List Char) (a : Ast) : Part → Prop
  | .choice => ∃ h, parseAltCore n cs = .ok ⟨a, rest, h⟩
  | .branch => ∃ h, parseConcatCore n cs = .ok ⟨a, rest, h⟩
  | .piece => ∃ h k, parseRepeatCore n cs = .ok ⟨⟨a, rest, h⟩, k⟩
  | .atom => ∃ h k, parseAtomCore n cs = .ok ⟨⟨a, rest, h⟩, k⟩

private theorem DerivesAt.complete (d : DerivesAt n k cs rest a) : Reads n cs rest a k := by
  induction d <;> simp only [Reads] at *
  case choice l r =>
    obtain ⟨sl, hl⟩ := l
    obtain ⟨sr, hr⟩ := r
    rw [parseAltCore, hl]
    simp only [bind, Except.bind, hr]
    exact ⟨sr.trans ((List.suffix_cons _ _).trans sl), trivial⟩
  case single stop l =>
    obtain ⟨s, hl⟩ := l
    rw [parseAltCore, hl]
    exact ⟨s, by simp [bind, Except.bind]⟩
  case empty h => rw [parseConcatCore, ite_eq_left h]; exact ⟨_, rfl⟩
  case branch nonempty _ _ r l =>
    obtain ⟨sl,_, hl⟩ := l
    obtain ⟨sr, hr⟩ := r
    rw [parseConcatCore, ite_eq_right nonempty, hl]
    simp only [bind, Except.bind, hr]
    exact ⟨sr.trans sl, trivial⟩
  case plain read ih =>
    obtain ⟨s,k,ha⟩ := ih
    rw [parseRepeatCore, ha]
    simp only [bind, Except.bind, quantifyCore, read]
    exact ⟨s,k,rfl⟩
  case count q read order limit product last ih =>
    obtain ⟨s,k,ha⟩ := ih
    rw [parseRepeatCore, ha]
    have bounded := fun h => Nat.not_lt.mpr (product h)
    simp only [bind, Except.bind, quantifyCore, read, last, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, gt_iff_lt, Nat.not_lt.mpr order, Nat.not_lt.mpr limit,
      not_and.mpr bounded, or_self, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
      pure, Except.pure]
    have sub := (dropNonGreedy q.rest).suffix.trans q.suffix
    exact ⟨sub.trans s,Nat.lt_of_le_of_lt sub.length_le k,rfl⟩
  case group g head bound _ ih =>
    obtain ⟨s, h⟩ := ih
    rw [parseAtomCore, head]
    simp only [bind, Except.bind, h, ge_iff_le, Nat.not_le.mpr bound, ↓reduceIte]
    have sub := (List.suffix_cons _ _).trans (s.trans g.suffix)
    exact ⟨sub.trans (List.suffix_cons _ _), Nat.lt_succ_of_le sub.length_le, trivial⟩
  case bracket body =>
    obtain ⟨h, eq⟩ := body.complete []
    rw [parseAtomCore]
    simp only [parseClassCore, eq, bind, Except.bind, List.append_nil]
    have sub := h.trans (stripClassNegation _).suffix
    exact ⟨sub.trans (List.suffix_cons _ _), Nat.lt_succ_of_le sub.length_le,trivial⟩
  case escape p h =>
    rw [parseAtomCore, h]
    exact ⟨p.suffix.trans (List.suffix_cons _ _),_,rfl⟩
  case dot | start | finish => rw [parseAtomCore]; exact ⟨List.suffix_cons _ _,_,rfl⟩
  case literal ok q =>
    simp at ok
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := ok
    rw [parseAtomCore.eq_8 _ _ _ e1 e2 e3 e4 e5 e6, q]
    exact ⟨List.suffix_cons _ _,_,rfl⟩

theorem Derives.unique (x : Derives k cs rest a) (y : Derives k cs tail b) :
    rest = tail ∧ a = b := by
  have hx := DerivesAt.complete x
  have hy := DerivesAt.complete y
  cases k <;> simp only [Reads] at hx hy <;> grind

private theorem quantified {p : Progress Ast cs} {q : Parsed Ast p.rest}
    (a : DerivesAt n .atom cs p.rest p.value) (h : quantifyCore p.value p.rest = .ok q) :
    DerivesAt n .piece cs q.rest q.value := by
  unfold quantifyCore at h
  cases eq : quantifier? p.rest with
  | none =>
    simp only [eq] at h
    cases h
    exact .plain a eq
  | some r =>
    simp only [eq] at h
    split at h
    · contradiction
    rename_i limits
    simp only [Bool.or_eq_true, decide_eq_true_eq] at limits
    split at h
    · contradiction
    rename_i nested
    simp only [Bool.and_eq_true, decide_eq_true_eq] at nested
    split at h
    · contradiction
    rename_i last
    cases h
    exact .count a eq (Nat.le_of_not_gt fun bad => limits (.inl bad))
      (Nat.le_of_not_gt fun bad => limits (.inr bad))
      (fun gt => Nat.le_of_not_gt fun bad => nested ⟨gt,bad⟩) (by simpa using last)

private theorem derive (captures : Nat) (cs : List Char) :
    ∀ p, parseAltCore captures cs = .ok p → DerivesAt captures .choice cs p.rest p.value := by
  induction captures, cs using parseAltCore.induct
    (motive2 := fun n cs => ∀ p, parseConcatCore n cs = .ok p → DerivesAt n .branch cs p.rest p.value)
    (motive3 := fun n cs => ∀ p, parseRepeatCore n cs = .ok p → DerivesAt n .piece cs p.rest p.value)
    (motive4 := fun n cs => ∀ p, parseAtomCore n cs = .ok p → DerivesAt n .atom cs p.rest p.value)
  case case1 left right =>
    intro result h
    rw [parseAltCore] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    have a := left p hp
    split at h
    · rename_i rest eq
      obtain ⟨q, hq, h⟩ := bind_ok h
      cases h
      rw [eq] at a
      exact .choice a (right p rest eq q hq)
    · rename_i last
      cases h
      exact .single a last
  case case2 endBranch _ h =>
    rw [parseConcatCore, ite_eq_left endBranch] at h
    cases h
    exact .empty endBranch
  case case3 more left right _ h =>
    rw [parseConcatCore, ite_eq_right more] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    exact .branch more (left p hp) (right p q hq)
  case case4 atom _ h =>
    rw [parseRepeatCore] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨q, hq, h⟩ := bind_ok h
    cases h
    exact quantified (atom p hp) hq
  case case5 _ h => rw [parseAtomCore] at h; contradiction
  case case6 n _ child _ h =>
    rw [parseAtomCore] at h
    obtain ⟨g, hg, h⟩ := bind_ok h
    specialize child g
    dsimp only at h child
    generalize d : (if g.value then n+1 else n) = depth at h
    split at h
    · contradiction
    rename_i bound
    obtain ⟨p, hp, h⟩ := bind_ok h
    split at h
    · rename_i r close
      cases h
      rw [← d] at hp
      have a := child p (by simpa using hp)
      rw [close] at a
      exact .group hg (d.symm ▸ Nat.lt_of_not_ge bound) a
    contradiction
  case case7 _ h =>
    rw [parseAtomCore] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases h
    unfold parseClassCore at hp
    obtain ⟨items, read, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨rs, cls, same⟩ := ClassBody.sound read
    simp only [same, List.append_nil]
    exact .bracket cls
  case case8 _ h =>
    rw [parseAtomCore] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases h
    exact .escape hp
  case case9 _ h => rw [parseAtomCore] at h; cases h; exact .dot
  case case10 _ h => rw [parseAtomCore] at h; cases h; exact .start
  case case11 _ h => rw [parseAtomCore] at h; cases h; exact .finish
  case case12 a b c d e f q _ h =>
    rw [parseAtomCore.eq_8 _ _ _ a b c d e f, ite_eq_left q] at h
    contradiction
  case case13 a b c d e f q _ h =>
    rw [parseAtomCore.eq_8 _ _ _ a b c d e f, ite_eq_right q] at h
    cases h
    exact .literal (by simp; exact ⟨a,b,c,d,e,f⟩) (by simpa using q)

/-- Size limits are part of the supported language. Height and size are
measured on the normalized shape, including Go's allocation-cache budget. -/
def WithinLimits (pattern : String) (a : Ast) : Prop :=
  let length := pattern.toList.length
  let groupClass := groupBeforeClass pattern.toList
  let started := decide (length + 1 ≥ maxSize / 16)
  let s := shapeWithCache (if groupClass then length else 1) started a
  let cache := s.closeCache started
  s.closeRunes a ≤ maxRunes ∧ ¬ s.mixed ∧ s.height ≤ maxHeight ∧ s.size ≤ maxSize ∧
    (cache.scale > 1 ∨ groupClass → cache.cost * cache.scale ≤ maxSize)

theorem parse_sound (pattern : String) (a : Ast) (h : Parser.parse pattern = .ok a) :
    Derives .choice pattern.toList [] a ∧ WithinLimits pattern a := by
  unfold Parser.parse at h
  obtain ⟨⟨x, rest⟩, parse, h⟩ := bind_ok h
  have tree : Derives .choice pattern.toList rest x := by
    unfold parseAlt at parse
    cases eq : parseAltCore 0 pattern.toList with
    | error => rw [eq] at parse; contradiction
    | ok p =>
      rw [eq] at parse
      cases parse
      exact derive _ _ p eq
  cases rest with
  | cons => contradiction
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold WithinLimits
    generalize eq : shapeWithCache _ _ x = s at h
    iterate 5
      split at h
      · contradiction
    rename_i runes mixed height size cost
    cases h
    refine ⟨tree, ?_⟩
    dsimp only
    rw [eq]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at cost
    exact ⟨Nat.le_of_not_gt runes, mixed, Nat.le_of_not_gt height, Nat.le_of_not_gt size,
      fun active => Nat.le_of_not_gt fun big => cost ⟨active,big⟩⟩

theorem parse_iff (pattern : String) (a : Ast) :
    Parser.parse pattern = .ok a ↔ Derives .choice pattern.toList [] a ∧ WithinLimits pattern a := by
  refine ⟨parse_sound _ _, ?_⟩
  rintro ⟨tree, runes, mixed, height, size, cost⟩
  obtain ⟨_, read⟩ := DerivesAt.complete tree
  have parsed : parseAlt pattern.toList = .ok (a, []) := by rw [parseAlt, read]; rfl
  unfold Parser.parse
  simp only [parsed, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pure, Except.pure, gt_iff_lt, Nat.not_lt.mpr runes, mixed, Nat.not_lt.mpr height,
    Nat.not_lt.mpr size, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  apply ite_eq_right
  exact fun large => absurd large.2 (Nat.not_lt.mpr (cost large.1))

end Cel.Regex
