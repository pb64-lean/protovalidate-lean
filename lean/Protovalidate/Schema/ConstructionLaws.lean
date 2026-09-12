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

end Protovalidate.Schema
