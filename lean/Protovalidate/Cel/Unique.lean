module

public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Cel

/-- Distinctness under the equality operation of the element's CEL type. -/
def uniqueBy (equal : α → α → Bool) (values : List α) : Prop :=
  values.Pairwise (fun left right => equal left right = false)

instance (equal : α → α → Bool) (values : List α) : Decidable (uniqueBy equal values) :=
  inferInstanceAs (Decidable (values.Pairwise _))

class CollectionList (collection : Type u) (element : outParam (Type v)) where
  toList : collection → List element

def toList [CollectionList collection element] (values : collection) : List element :=
  CollectionList.toList values

instance : CollectionList (List α) α := ⟨id⟩
instance : CollectionList (Array α) α := ⟨Array.toList⟩
instance [BEq α] [Hashable α] : CollectionList (Std.HashMap α β) α := ⟨fun values => values.toList.map Prod.fst⟩

/-- Quantified CEL predicates on a protobuf map range over its keys. -/
instance [BEq α] [Hashable α] [LawfulBEq α] (m : Std.HashMap α β)
    (p : α → Prop) [DecidablePred p] : Decidable (∀ k ∈ m, p k) :=
  decidable_of_iff (∀ k ∈ m.keys, p k) (by simp only [Std.HashMap.mem_keys])

instance [BEq α] [Hashable α] [LawfulBEq α] (m : Std.HashMap α β)
    (p : α → Prop) [DecidablePred p] : Decidable (∃ k ∈ m, p k) :=
  decidable_of_iff (∃ k ∈ m.keys, p k) (by simp only [Std.HashMap.mem_keys])

def containsBy (equal : α → β → Bool) (value : α) (values : List β) : Bool :=
  values.any (equal value)

/-- Compare sequences without coercing either element type to the other. -/
def listEqBy (xs : List α) (ys : List β) (eq : α → β → Bool) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun p => eq p.1 p.2)

end Cel
