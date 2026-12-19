module

public import Protovalidate.Schema.Program

public section
namespace Protovalidate.Schema
open Cel.Source Program

namespace Program

@[local simp] theorem append (a b : Program α) (x : α) :
    valid (a ++ b) x = true ↔ valid a x = true ∧ valid b x = true := by
  simp [valid]

@[local simp] theorem optional_valid (k : String) (o : Option β) (test : β → α → Bool) (x : α) :
    valid (optional k o test) x = true ↔ ∀ b, o = some b → test b x = true := by
  cases o <;> simp [optional, valid]

@[local simp] theorem enabled_valid (k : String) (b : Bool) (test : α → Bool) (x : α) :
    valid (enabled k b test) x = true ↔ (b = true → test x = true) := by
  cases b <;> simp [enabled, valid]

theorem choices_valid (eq : α → α → Bool) (a b : List α) (x : α) :
    valid (choices eq a b) x = true ↔
      (a = [] ∨ ∃ y ∈ a, eq x y = true) ∧ (∀ y ∈ b, eq x y = false) := by
  simp [choices, List.any_eq_true, List.any_eq_false]
  grind

@[local simp] theorem choices_eq [BEq α] [LawfulBEq α] (a b : List α) (x : α) :
    valid (choices (· == ·) a b) x = true ↔ (a = [] ∨ x ∈ a) ∧ x ∉ b := by
  simp [choices_valid]
  grind

@[local simp] theorem lengths_valid (r : LengthRules) (measure : α → Nat) (key exact : String) (x : α) :
    valid (lengths r measure key exact) x = true ↔ r.Accepts (measure x) := by
  rcases r with ⟨c,l,h⟩
  cases c <;> cases l <;> cases h <;> simp [lengths, LengthRules.Accepts] <;> grind

theorem range_valid (o : NumericOrder α) (r : NumericRules α) (x : α) :
    valid (range o r) x = true ↔ r.rangeHolds o x := by
  rcases r with ⟨c, l, h, i, e⟩
  cases l <;> cases h <;>
    simp [valid, range, NumericRules.rangeHolds, NumericRules.ordered,
      NumericRules.lowerHolds, NumericRules.upperHolds]

@[local simp] theorem numeric_valid (o : NumericOrder α) (r : NumericRules α) (x : α) :
    valid (numeric o r) x = true ↔ r.Accepts o x := by
  simp only [numeric, append, range_valid, optional_valid, choices_valid,
    NumericRules.Accepts, and_assoc]

theorem formatKey_valid (f : TextFormat) :
    formatKey f ≠ "" ∧ formats.lookup (formatKey f) = some f := by
  cases f <;> decide

theorem strings_valid (p : Primitives) (r : StringRules) (x : String) :
    valid (strings p r) x = true ↔ r.Accepts p x := by
  have format : valid (r.format.toList.map fun f =>
      ⟨formatKey f, p.format f, f != .uriReference⟩) x = true ↔
      (∀ f, r.format = some f → p.format f x = true) := by
    cases r.format <;> simp [valid]
  simp [strings, StringRules.Accepts, format, flip, and_assoc]

theorem bytes_valid (p : Primitives) (r : BytesRules) (x : List UInt8) :
    valid (bytes p r) x = true ↔ r.Accepts p x := by
  simp [bytes, BytesRules.Accepts, flip]

theorem enumeration_valid (r : EnumRules) (x : Int) :
    valid (enumeration r) x = true ↔ r.Accepts x := by
  simp [enumeration, EnumRules.Accepts]

theorem distinct_valid (p : Primitives) (xs : List Value) :
    distinct p xs = true ↔ xs.Pairwise (fun a b => p.equal a b = .ok false) := by
  have eq (r : Except Fault Bool) : r.toOption = some false ↔ r = .ok false := by
    cases r <;> simp [Except.toOption]
  simp [distinct, eq]

end Program

theorem Standard.program_valid (p : Primitives) (r : Standard) (x : r.Subject) :
    (r.program p).valid x = true ↔ r.Accepts p (r.observe x) := by
  revert x
  cases r <;> simp [Standard.Subject, Standard.program, Standard.observe, Standard.Accepts,
    Program.bytes_valid, Program.strings_valid,
    Program.enumeration_valid, Program.distinct_valid, Program.numeric_valid, Program.lengths_valid,
    Program.append, Program.enabled_valid, Program.optional_valid]

/-- The descriptor lists the actual ordered diagnostic IDs of the executable
program. Collecting IDs does not depend on a choice of recognizers. -/
theorem Standard.ids_eq (native : Cel.Source.Primitives.Native) (r : Standard) (family : String) :
    r.ids family = (r.program (.ofCel native)).map (Test.ids family) := by
  cases r <;> try rfl
  case string =>
    simp only [Standard.ids, Standard.program, Standard.Subject, strings, List.map_append, Program.optional, List.map_map]
    rfl
  case repeated r b =>
    simp only [Standard.ids, Standard.program, Standard.Subject, List.map_append]
    cases b <;> rfl

theorem Standard.no_failure (p : Primitives) (family : String) (r : Standard) (x : r.Subject) :
    r.failureId p family x = none ↔ r.Accepts p (r.observe x) := by
  simp [Standard.failureId, Program.first_none, Standard.program_valid]

theorem Certificate.compiled (native : Cel.Source.Primitives.Native) (r : Standard) (x : r.Subject) :
    Certificate native (.atom (.standard r)) (r.observe x)
      ((r.program (.ofCel native)).valid x = true) :=
  ⟨r.program_valid _ x⟩

end Protovalidate.Schema
