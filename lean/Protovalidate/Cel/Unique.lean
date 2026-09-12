module

public import Std.Data.HashMap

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

def containsBy (equal : α → β → Bool) (value : α) (values : List β) : Bool :=
  values.any (equal value)

end Cel
