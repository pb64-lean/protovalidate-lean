module

public import Protovalidate.Schema.Certificate
public import Std.Data.HashMap.Lemmas
import Std.Data.DHashMap.Internal.WF
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic

@[expose] public section

namespace Protovalidate.Schema

theorem hashMap_values [BEq α] [Hashable α] (value : Std.HashMap α β) :
    value.values = value.toList.map Prod.snd := by
  change value.inner.inner.values = (Std.DHashMap.Raw.Const.toList value.inner.inner).map Prod.snd
  rw [Std.DHashMap.Internal.Raw.values_eq_values_toListModel,
    Std.DHashMap.Internal.Raw.Const.toList_eq_toListModel_map]
  simp [Std.Internal.List.values_eq_map, List.map_map]

theorem hashMap_keys [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (value : Std.HashMap α β) : value.keys = value.toList.map Prod.fst :=
  Std.HashMap.map_fst_toList_eq_keys.symm

theorem active_atMostOne (active : α → Bool) (values : List α) :
    (values.filter active).length ≤ 1 ↔
      values.Pairwise (fun a b => ¬(active a = true ∧ active b = true)) := by
  induction values with
  | nil => simp
  | cons head tail ih =>
      cases present : active head with
      | false => simpa [List.filter_cons, present, List.pairwise_cons] using ih
      | true =>
          have lengthZero : (tail.filter active).length + 1 ≤ 1 ↔
              (tail.filter active).length = 0 := by omega
          simp only [List.filter_cons, present, ↓reduceIte, List.length_cons,
            lengthZero, List.length_eq_zero_iff,
            List.filter_eq_nil_iff, List.pairwise_cons, true_and]
          constructor
          · intro absent
            refine ⟨absent, ?_⟩
            exact List.pairwise_of_forall_mem_list fun a ha _ _ together => absent a ha together.1
          · exact And.left

theorem active_oneof (active : α → Bool) (values : List α) (required : Bool) :
    ((values.filter active).length ≤ 1 ∧ (required = true → (values.filter active).length = 1)) ↔
      values.Pairwise (fun a b => ¬(active a = true ∧ active b = true)) ∧
        (required = true → ∃ value ∈ values, active value = true) := by
  rw [← active_atMostOne]
  have present : (∃ value ∈ values, active value = true) ↔ 0 < (values.filter active).length := by
    rw [List.length_pos_iff]
    constructor
    · rintro ⟨value, member, enabled⟩ empty
      have included := List.mem_filter.mpr ⟨member, enabled⟩
      simpa [empty] using included
    · intro nonempty
      obtain ⟨value, member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨value, (List.mem_filter.mp member).1, (List.mem_filter.mp member).2⟩
  rw [present]
  constructor
  · rintro ⟨bound, requiredPresent⟩
    refine ⟨bound, fun enabled => ?_⟩
    have count := requiredPresent enabled
    omega
  · rintro ⟨bound, requiredPresent⟩
    refine ⟨bound, fun enabled => ?_⟩
    have count := requiredPresent enabled
    omega

theorem Rules.accepts_oneof_iff (meaning : Atom → Cel.Source.Value → Prop)
    (names : List String) (required : Bool) (value : Cel.Source.Value) :
    (Rules.oneof names required).Accepts meaning value ↔
      (∀ name ∈ names, ∃ present contents, value.field? name = some (present, contents)) ∧
      names.Pairwise (fun a b => ¬((value.field? a).any (·.1) = true ∧
        (value.field? b).any (·.1) = true)) ∧
      (required = true → ∃ name ∈ names, (value.field? name).any (·.1) = true) :=
  and_congr Iff.rfl (active_oneof _ _ _)

theorem Rules.accepts_message_object (meaning : Atom → Cel.Source.Value → Prop)
    (name actual : String) (fields : List (String × Bool × Cel.Source.Value)) (body : Rules Atom) :
    (Rules.message name body).Accepts meaning (.object actual fields) ↔
      actual = name ∧ body.Accepts meaning (.object actual fields) := Iff.rfl

theorem Rules.accepts_and (meaning : Atom → Cel.Source.Value → Prop)
    (left right : Rules Atom) (value : Cel.Source.Value) :
    (Rules.and left right).Accepts meaning value ↔ left.Accepts meaning value ∧ right.Accepts meaning value := Iff.rfl

theorem Rules.accepts_field (meaning : Atom → Cel.Source.Value → Prop)
    (field : Field) (body : Rules Atom) (value : Cel.Source.Value) :
    (Rules.field field body).Accepts meaning value ↔
      (match value.field? field.name with
      | none => False
      | some (present, contents) => field.Accepts present (body.Accepts meaning contents)) := Iff.rfl

theorem Rules.accepts_pass (meaning : Atom → Cel.Source.Value → Prop) (value : Cel.Source.Value) :
    (Rules.pass : Rules Atom).Accepts meaning value ↔ True := Iff.rfl

theorem Rules.accepts_atom (meaning : Atom → Cel.Source.Value → Prop)
    (annotation : Atom) (value : Cel.Source.Value) :
    (Rules.atom annotation).Accepts meaning value ↔ meaning annotation value := Iff.rfl

theorem Rules.accepts_each (meaning : Atom → Cel.Source.Value → Prop)
    (body : Rules Atom) (values : List Cel.Source.Value) :
    (Rules.each body).Accepts meaning (.list values) ↔
      ∀ value ∈ values, body.Accepts meaning value := Iff.rfl

theorem Rules.accepts_keys (meaning : Atom → Cel.Source.Value → Prop)
    (body : Rules Atom) (values : List (Cel.Source.Value × Cel.Source.Value)) :
    (Rules.keys body).Accepts meaning (.map values) ↔
      ∀ value ∈ values, body.Accepts meaning value.1 := Iff.rfl

theorem Rules.accepts_values (meaning : Atom → Cel.Source.Value → Prop)
    (body : Rules Atom) (values : List (Cel.Source.Value × Cel.Source.Value)) :
    (Rules.values body).Accepts meaning (.map values) ↔
      ∀ value ∈ values, body.Accepts meaning value.2 := Iff.rfl

theorem Rules.accepts_item (meaning : Atom → Cel.Source.Value → Prop)
    (ignore : Ignore) (required : Bool) (body : Rules Atom) (value : Cel.Source.Value) :
    (Rules.item ignore required body).Accepts meaning value ↔
      (if ignore = .always then True
       else if ignore = .ifZeroValue then IsZero value ∨ body.Accepts meaning value
       else body.Accepts meaning value) := Iff.rfl

end Protovalidate.Schema
