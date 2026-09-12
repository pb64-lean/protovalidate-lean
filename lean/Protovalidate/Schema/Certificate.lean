module

public import Protovalidate.Schema.Meaning

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source

/-- A checked correspondence between a compiled predicate and a particular
original schema subtree on the observed source value. -/
structure Certificate (native : Cel.Source.Primitives.Native) (rules : MessageRules)
    (value : Value) (predicate : Prop) : Prop where
  equivalent : predicate ↔ rules.Accepts native value

namespace Certificate

theorem pass (native : Cel.Source.Primitives.Native) (value : Value) :
    Certificate native .pass value True := ⟨Iff.rfl⟩

theorem standard (native : Cel.Source.Primitives.Native) (rules : Standard) (value : Value)
    (predicate : Prop) (checked : predicate ↔ rules.Accepts (.ofCel native) value) :
    Certificate native (.atom (.standard rules)) value predicate := ⟨checked⟩

theorem cel (native : Cel.Source.Primitives.Native) (rule : CelRule) (value : Value)
    (predicate : Prop) (checked : predicate ↔ Cel.Source.accepts
      (Cel.Source.eval native rule.depth
        (Environment.forValue native value) rule.expression)) :
    Certificate native (.atom (.cel rule)) value predicate := ⟨checked⟩

theorem and (left : Certificate native leftRules value p)
    (right : Certificate native rightRules value q) :
    Certificate native (.and leftRules rightRules) value (p ∧ q) := by
  constructor
  exact and_congr left.equivalent right.equivalent

theorem congr (checked : Certificate native rules value p) (equivalent : q ↔ p) :
    Certificate native rules value q := ⟨equivalent.trans checked.equivalent⟩

theorem field (descriptor : Field) (observed : value.field? descriptor.name = some (present, contents))
    (body : Certificate native rules contents p) :
    Certificate native (.field descriptor rules) value (descriptor.Accepts present p) := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, observed]
  exact Field.accepts_congr descriptor present body.equivalent

theorem message (name : String) (fields : List (String × Bool × Value))
    (body : Certificate native rules (.object name fields) p) :
    Certificate native (.message name rules) (.object name fields) p := by
  constructor
  simpa only [MessageRules.Accepts, Rules.Accepts, true_and] using body.equivalent

theorem each (observed : List Value) (predicate : Value → Prop)
    (elements : ∀ value ∈ observed, Certificate native rules value (predicate value)) :
    Certificate native (.each rules) (.list observed) (∀ value ∈ observed, predicate value) := by
  constructor
  exact forall_congr' fun value => forall_congr' fun member => (elements value member).equivalent

theorem keys (observed : List (Value × Value)) (predicate : Value → Prop)
    (elements : ∀ entry ∈ observed, Certificate native rules entry.1 (predicate entry.1)) :
    Certificate native (.keys rules) (.map observed) (∀ entry ∈ observed, predicate entry.1) := by
  constructor
  exact forall_congr' fun entry => forall_congr' fun member => (elements entry member).equivalent

theorem values (observed : List (Value × Value)) (predicate : Value → Prop)
    (elements : ∀ entry ∈ observed, Certificate native rules entry.2 (predicate entry.2)) :
    Certificate native (.values rules) (.map observed) (∀ entry ∈ observed, predicate entry.2) := by
  constructor
  exact forall_congr' fun entry => forall_congr' fun member => (elements entry member).equivalent

theorem item (ignore : Ignore) (required : Bool) (body : Certificate native rules value p) :
    Certificate native (.item ignore required rules) value
      (if ignore = .always then True else if ignore = .ifZeroValue then IsZero value ∨ p else p) := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, body.equivalent]

theorem observed_list [Reflect α] (values : List α) (predicate : α → Prop)
    (elements : ∀ value ∈ values, Certificate native rules (reflect value) (predicate value)) :
    Certificate native (.each rules) (reflect values) (∀ value ∈ values, predicate value) := by
  constructor
  change (∀ value ∈ values, predicate value) ↔
    ∀ value ∈ values.map reflect, Rules.Accepts (Annotation.Accepts native) rules value
  simp only [List.forall_mem_map]
  exact forall_congr' fun value => forall_congr' fun member => (elements value member).equivalent

theorem observed_array [Reflect α] (values : Array α) (predicate : α → Prop)
    (elements : ∀ value ∈ values, Certificate native rules (reflect value) (predicate value)) :
    Certificate native (.each rules) (reflect values) (∀ value ∈ values, predicate value) := by
  simpa only [reflect, Reflect.reflect, Array.mem_toList_iff] using
    observed_list values.toList predicate (fun value member => elements value (by simpa using member))

end Certificate

end Protovalidate.Schema
