module

public import Protovalidate.Cel.Regex
import all CommonUtils.Pattern.Regex.Grammar

/-! Apply CEL's code point limits to derivations of the shared grammar. -/

@[expose] public section
namespace Cel.Regex

export CommonUtils.Pattern.Regex (ClassBody Part DerivesAt Derives)

theorem Derives.unique (x : Derives k cs rest a) (y : Derives k cs tail b) :
    rest = tail ∧ a = b :=
  CommonUtils.Pattern.Regex.Derives.unique x y

private theorem parseAlt_iff (cs rest : List Char) (a : Ast) :
    Parser.parseAlt cs = .ok (a, rest) ↔ Derives .choice cs rest a := by
  constructor
  · intro h
    unfold Parser.parseAlt at h
    cases eq : CommonUtils.Pattern.Regex.Parser.parseAltCore 0 cs with
    | error => rw [eq] at h; contradiction
    | ok p =>
      rw [eq] at h
      cases p
      cases h
      exact CommonUtils.Pattern.Regex.derive _ _ _ eq
  · intro tree
    obtain ⟨_, read⟩ := CommonUtils.Pattern.Regex.DerivesAt.complete tree
    rw [Parser.parseAlt, read]
    rfl

open Parser CommonUtils.Pattern.Regex.Parser

def WithinLimits (pattern : String) (a : Ast) : Prop :=
  let length := pattern.toList.length
  let groupClass := groupBeforeClass pattern.toList
  let started := decide (length + 1 ≥ maxSize / 16)
  let s := patternShape pattern.toList (if groupClass then length else 1) started a
  let cache := s.closeCache started
  s.closeRunes a ≤ maxRunes ∧ ¬ s.mixed ∧ s.height ≤ maxHeight ∧ s.size ≤ maxSize ∧
    (cache.scale > 1 ∨ groupClass → cache.cost * cache.scale ≤ maxSize)

theorem parse_sound (pattern : String) (a : Ast) (h : Parser.parse pattern = .ok a) :
    Derives .choice pattern.toList [] a ∧ WithinLimits pattern a := by
  unfold Parser.parse at h
  obtain ⟨⟨x, rest⟩, parse, h⟩ := CommonUtils.Pattern.Regex.bind_ok h
  have tree := (parseAlt_iff _ _ _).mp parse
  cases rest with
  | cons => contradiction
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold WithinLimits
    generalize eq : patternShape _ _ _ x = s at h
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
  have parsed := (parseAlt_iff _ _ _).mpr tree
  unfold Parser.parse
  simp only [parsed, bind, Except.bind, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pure, Except.pure, gt_iff_lt, Nat.not_lt.mpr runes, mixed, Nat.not_lt.mpr height,
    Nat.not_lt.mpr size, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  apply ite_eq_right
  exact fun large => absurd large.2 (Nat.not_lt.mpr (cost large.1))

end Cel.Regex
