module

public import Protovalidate.Schema.CollectionLaws
public import Protovalidate.Schema.ProgramLaws
public import Protovalidate.Cel.SourceCertificate

/-! Structural proof rules for generated native predicates. A slot observation
is mandatory even if its annotation always skips the body. -/

@[expose] public section
namespace Protovalidate.Schema
open Cel.Source

def Field.needsPresence (d : Field) : Bool :=
  d.ignore != .always && d.required && d.oneof.isNone

def Field.runs (d : Field) (present : Bool) : Bool :=
  d.ignore != .always && (present || !(d.hasPresence || d.ignore == .ifZeroValue))

def Field.guard (d : Field) (present : Bool) (p : Prop) : Prop :=
  (d.needsPresence = true → present = true) ∧ (d.runs present = true → p)

theorem Field.guard_iff (d : Field) (present : Bool) (p q : Prop)
    (body : d.runs present = true → (p ↔ q)) :
    d.guard present p ↔ d.Accepts present q := by
  unfold guard needsPresence runs at *
  simp [Field.Accepts] at *
  split <;> grind

namespace Certificate

theorem checked (rule : CelRule)
    (c : Certified native (Environment.forValue native value) rule.depth rule.expression yes no) :
    Certificate native (.atom (.cel rule)) value yes := ⟨c.acceptance⟩

theorem fieldWhen (d : Field) (slot : value.field? d.name = some (present, contents))
    (body : d.runs present = true → Certificate native rules contents p) :
    Certificate native (.field d rules) value (d.guard present p) := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, slot]
  exact d.guard_iff _ _ _ fun enabled => (body enabled).equivalent

theorem implicitField (d : Field) (slot : value.field? d.name = some (present, contents))
    (body : d.runs (nonzero contents) = true → Certificate native rules contents p) :
    Certificate native (.implicitField d rules) value (d.guard (nonzero contents) p) := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, slot]
  exact d.guard_iff _ _ _ fun enabled => (body enabled).equivalent

theorem ignored (d : Field) (slot : value.field? d.name = some (present, contents))
    (skip : d.ignore = .always) : Certificate native (.field d rules) value True := by
  constructor
  simp [MessageRules.Accepts, Rules.Accepts, slot, Field.Accepts, skip]

/-- Applies to an ordinary optional or to a real oneof projected to an
option. In the absent case no certificate for a fabricated payload is needed. -/
theorem optional (d : Field) (explicit : d.hasPresence = true) (active : d.ignore ≠ .always)
    (x : Option α) (observe : α → Value) (fallback : Value) (predicate : α → Prop)
    (slot : value.field? d.name = some (x.isSome, (x.map observe).getD fallback))
    (body : ∀ y, x = some y → Certificate native rules (observe y) (predicate y)) :
    Certificate native (.field d rules) value
      ((d.required = true → d.oneof = none → x.isSome = true) ∧ ∀ y, x = some y → predicate y) := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, slot]
  cases x with
  | none => simp [Field.Accepts, active, explicit]
  | some y => simpa [Field.Accepts, active, MessageRules.Accepts] using (body y rfl).equivalent

theorem itemWhen (ignore : Ignore) (required : Bool)
    (body : ignore ≠ .always → (ignore = .ifZeroValue → ¬ IsZero value) →
      Certificate native rules value p) :
    Certificate native (.item ignore required rules) value
      (ignore ≠ .always → (ignore = .ifZeroValue → ¬ IsZero value) → p) := by
  constructor
  cases ignore <;> by_cases zero : IsZero value <;>
    simp [MessageRules.Accepts, Rules.Accepts, zero] at body ⊢
  all_goals exact body.equivalent

theorem oneof (names : List String) (required : Bool) (active : String → Bool)
    (slots : ∀ name ∈ names, ∃ contents, value.field? name = some (active name, contents)) :
    Certificate native (.oneof names required) value
      (names.Pairwise (fun a b => ¬(active a = true ∧ active b = true)) ∧
        (required = true → ∃ name ∈ names, active name = true)) := by
  constructor
  rw [← active_oneof]
  have same : names.filter active = names.filter (fun n => (value.field? n).any (·.1)) := by
    apply List.filter_congr
    intro n member
    obtain ⟨_, h⟩ := slots n member
    rw [h]; rfl
  simp only [MessageRules.Accepts, Rules.Accepts, same]
  exact (and_iff_right (fun n hn => ⟨active n, slots n hn⟩)).symm

variable [BEq κ] [Hashable κ] [Reflect κ] [Reflect ν]

theorem observed_keys [EquivBEq κ] [LawfulHashable κ] (m : Std.HashMap κ ν) (predicate : κ → Prop)
    (keys : ∀ k ∈ m.keys, Certificate native rules (reflect k) (predicate k)) :
    Certificate native (.keys rules) (reflect m) (∀ k ∈ m.keys, predicate k) := by
  constructor
  simp only [hashMap_keys, MessageRules.Accepts, reflect, Reflect.reflect, Rules.Accepts,
    List.forall_mem_map] at keys ⊢
  exact forall_congr' fun pair => forall_congr' fun member => (keys pair member).equivalent

theorem observed_values (m : Std.HashMap κ ν) (predicate : ν → Prop)
    (values : ∀ v ∈ m.values, Certificate native rules (reflect v) (predicate v)) :
    Certificate native (.values rules) (reflect m) (∀ v ∈ m.values, predicate v) := by
  constructor
  simp only [hashMap_values, MessageRules.Accepts, reflect, Reflect.reflect, Rules.Accepts,
    List.forall_mem_map] at values ⊢
  exact forall_congr' fun pair => forall_congr' fun member => (values pair member).equivalent

/-- Composes with both validation and refinement construction. -/
theorem validate_iff (c : Certificate native rules value p) (d : Decision p) (mk : p → α) :
    (d.toExcept mk).isOk = true ↔ rules.Accepts native value := by
  rw [← c.equivalent]
  cases d with
  | ok h => exact ⟨fun _ => h, fun _ => rfl⟩
  | fail h => exact ⟨fun no => (nomatch no), fun hp => absurd hp h⟩

end Certificate
end Protovalidate.Schema
