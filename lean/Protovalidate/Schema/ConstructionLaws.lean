module

public import Protovalidate.Runtime
public import Protovalidate.Cel.SourceValue

@[expose] public section

namespace Protovalidate.Schema

theorem subtypeOption_value {p : α → Prop} (value : Option α)
    (valid : ∀ item, value = some item → p item) :
    (Protovalidate.subtypeOption value valid).map Subtype.val = value := by
  cases value <;> rfl

theorem subtypeRequired_value {p : α → Prop} (value : Option α)
    (present : value.isSome) (valid : ∀ item, value = some item → p item) :
    some (Protovalidate.subtypeRequired value present valid).val = value := by
  cases value with
  | none => contradiction
  | some item => rfl

theorem getSome_value (value : Option α) (present : value.isSome) :
    some (Protovalidate.getSome value present) = value := by
  cases value with
  | none => contradiction
  | some item => rfl

theorem mapRequired_selected {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β) (present : value.isSome)
    (valid : ∀ item, value = some item → p item) (item : α)
    (selected : value = some item) :
    Protovalidate.mapRequired value make present valid = make item (valid item selected) := by
  subst value
  rfl

theorem mapOption_selected {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β)
    (valid : ∀ item, value = some item → p item) (item : α)
    (selected : value = some item) :
    Protovalidate.mapOption value make valid = some (make item (valid item selected)) := by
  subst value
  rfl

theorem mapOption_absent {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β)
    (valid : ∀ item, value = some item → p item) (absent : value = none) :
    Protovalidate.mapOption value make valid = none := by
  subst value
  rfl

theorem mapOption_observe {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β)
    (valid : ∀ item, value = some item → p item)
    (observe : β → γ) (original : α → γ)
    (preserves : ∀ item proof, observe (make item proof) = original item) :
    (Protovalidate.mapOption value make valid).map observe = value.map original := by
  cases value <;> simp [Protovalidate.mapOption, preserves]

theorem mapRequired_observe {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β) (present : value.isSome)
    (valid : ∀ item, value = some item → p item)
    (observe : β → γ) (original : α → γ)
    (preserves : ∀ item proof, observe (make item proof) = original item) :
    some (observe (Protovalidate.mapRequired value make present valid)) = value.map original := by
  cases value with
  | none => contradiction
  | some item => simp [Protovalidate.mapRequired, preserves]

theorem mapArray_observe {p : α → Prop} (values : Array α)
    (make : (item : α) → p item → β) (valid : ∀ item ∈ values, p item)
    (observe : β → γ) (original : α → γ)
    (preserves : ∀ item proof, observe (make item proof) = original item) :
    (Protovalidate.mapArray values make valid).map observe = values.map original := by
  simp [Protovalidate.mapArray, Array.map_map, preserves]

theorem mapArray_reflect [Cel.Source.Reflect α] [Cel.Source.Reflect β]
    {p : α → Prop} (values : Array α) (make : (item : α) → p item → β)
    (valid : ∀ item ∈ values, p item)
    (preserves : ∀ item proof, Cel.Source.reflect (make item proof) = Cel.Source.reflect item) :
    Cel.Source.reflect (Protovalidate.mapArray values make valid) = Cel.Source.reflect values := by
  have observed := congrArg Array.toList
    (mapArray_observe values make valid Cel.Source.reflect Cel.Source.reflect preserves)
  simp only [Array.toList_map] at observed
  exact congrArg Cel.Source.Value.list observed

theorem mapArray_observe_list {p : α → Prop} (values : Array α)
    (make : (item : α) → p item → β) (valid : ∀ item ∈ values, p item)
    (observe : β → γ) (original : α → γ)
    (preserves : ∀ item proof, observe (make item proof) = original item) :
    (Protovalidate.mapArray values make valid).toList.map observe = values.toList.map original := by
  simpa only [Array.toList_map] using congrArg Array.toList
    (mapArray_observe values make valid observe original preserves)

theorem mapOption_presence {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β)
    (valid : ∀ item, value = some item → p item) :
    (Protovalidate.mapOption value make valid).isSome = value.isSome := by
  cases value <;> rfl

theorem mapOption_contents {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β)
    (valid : ∀ item, value = some item → p item)
    (forget : β → α) (observe : α → γ) (empty : γ)
    (preserves : ∀ item proof, observe (forget (make item proof)) = observe item) :
    (match (generalizing := false) (Protovalidate.mapOption value make valid).map forget with
     | some item => observe item | none => empty) =
    (match (generalizing := false) value with | some item => observe item | none => empty) := by
  cases value <;> simp [Protovalidate.mapOption, preserves]

theorem mapRequired_contents {p : α → Prop} (value : Option α)
    (make : (item : α) → p item → β) (present : value.isSome)
    (valid : ∀ item, value = some item → p item)
    (forget : β → α) (observe : α → γ) (empty : γ)
    (preserves : ∀ item proof, observe (forget (make item proof)) = observe item) :
    observe (forget (Protovalidate.mapRequired value make present valid)) =
    (match (generalizing := false) value with | some item => observe item | none => empty) := by
  cases value with
  | none => contradiction
  | some item => simp [Protovalidate.mapRequired, preserves]

/-- Erasure may discard unknown fields. The observation used by the schema
is stable through validated construction; this also holds in containers. -/
class Restores {p : α → Prop} (build : ∀ x, p x → β) (forget : β → α) (observe : α → γ) : Prop where
  same : ∀ x h, observe (forget (build x h)) = observe x

namespace Restores
variable {p : α → Prop} {build : ∀ x, p x → β} {forget : β → α} {observe : α → γ}
    [r : Restores build forget observe]

theorem optional (x : Option α) (h : ∀ y, x = some y → p y) :
    ((Protovalidate.mapOption x build h).map forget).map observe = x.map observe := by
  cases x <;> simp [Protovalidate.mapOption, r.same]

theorem required (x : Option α) (active : x.isSome) (h : ∀ y, x = some y → p y) :
    (some (forget (Protovalidate.mapRequired x build active h))).map observe = x.map observe := by
  cases x with
  | none => contradiction
  | some _ => simp [Protovalidate.mapRequired, r.same]

theorem repeated (xs : Array α) (h : ∀ x ∈ xs, p x) :
    ((Protovalidate.mapArray xs build h).map forget).toList.map observe = xs.toList.map observe := by
  simp only [Array.toList_map, List.map_map]
  exact mapArray_observe_list xs build h (observe ∘ forget) observe r.same

theorem array [Cel.Source.Reflect α] [s : Restores build forget (@Cel.Source.reflect α _)]
    (xs : Array α) (h : ∀ x ∈ xs, p x) :
    Cel.Source.reflect ((Protovalidate.mapArray xs build h).map forget) = Cel.Source.reflect xs :=
  congrArg Cel.Source.Value.list (s.repeated xs h)

end Restores
end Protovalidate.Schema
