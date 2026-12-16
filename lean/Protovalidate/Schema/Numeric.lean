module

public section

namespace Protovalidate.Schema

structure NumericBound (α : Type) where
  value : α
  inclusive : Bool
  deriving Repr, BEq

structure NumericRules (α : Type) where
  constant : Option α := none
  lower : Option (NumericBound α) := none
  upper : Option (NumericBound α) := none
  inside : List α := []
  outside : List α := []
  deriving Repr, BEq

/-- Equality and order are explicit so IEEE NaN is not assigned Lean equality. -/
structure NumericOrder (α : Type) where
  equal : α → α → Bool
  less : α → α → Bool
  lessEqual : α → α → Bool

namespace NumericRules

@[expose] def lowerHolds (order : NumericOrder α) (bound : NumericBound α) (value : α) : Prop :=
  (if bound.inclusive then order.lessEqual bound.value value else order.less bound.value value) = true

@[expose] def upperHolds (order : NumericOrder α) (bound : NumericBound α) (value : α) : Prop :=
  (if bound.inclusive then order.lessEqual value bound.value else order.less value bound.value) = true

/-- Equal endpoints always use conjunction, regardless of inclusivity. -/
@[expose] def ordered (order : NumericOrder α) (lower upper : NumericBound α) : Bool :=
  order.lessEqual lower.value upper.value

@[expose] def rangeHolds (order : NumericOrder α) (rules : NumericRules α) (value : α) : Prop :=
  match rules.lower, rules.upper with
  | none, none => True
  | some lower, none => lowerHolds order lower value
  | none, some upper => upperHolds order upper value
  | some lower, some upper =>
    if ordered order lower upper then
      lowerHolds order lower value ∧ upperHolds order upper value
    else
      -- An unordered pair (NaN) does not constitute a reversed range.
      order.less upper.value lower.value = true ∧
        (upperHolds order upper value ∨ lowerHolds order lower value)

@[expose] def Accepts (order : NumericOrder α) (rules : NumericRules α) (value : α) : Prop :=
  (∀ constant, rules.constant = some constant → order.equal value constant = true) ∧
  rangeHolds order rules value ∧
  (rules.inside = [] ∨ ∃ constant ∈ rules.inside, order.equal value constant = true) ∧
  (∀ constant ∈ rules.outside, order.equal value constant = false)

@[expose] def map (f : α → β) (rules : NumericRules α) : NumericRules β := {
  constant := rules.constant.map f
  lower := rules.lower.map (fun bound => ⟨f bound.value, bound.inclusive⟩)
  upper := rules.upper.map (fun bound => ⟨f bound.value, bound.inclusive⟩)
  inside := rules.inside.map f
  outside := rules.outside.map f
}

end NumericRules

namespace NumericOrder

@[expose] def int : NumericOrder Int := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩
@[expose] def nat : NumericOrder Nat := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩
@[expose] def int32 : NumericOrder Int32 := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩
@[expose] def int64 : NumericOrder Int64 := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩
@[expose] def uint32 : NumericOrder UInt32 := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩
@[expose] def uint64 : NumericOrder UInt64 := ⟨(· == ·), (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩

structure Preserves (source : NumericOrder α) (target : NumericOrder β) (f : α → β) : Prop where
  equal : ∀ a b, source.equal a b = target.equal (f a) (f b)
  less : ∀ a b, source.less a b = target.less (f a) (f b)
  lessEqual : ∀ a b, source.lessEqual a b = target.lessEqual (f a) (f b)

theorem Preserves.range {source : NumericOrder α} {target : NumericOrder β} {f : α → β}
    (preserves : Preserves source target f) (rules : NumericRules α) (value : α) :
    NumericRules.rangeHolds target (rules.map f) (f value) ↔ NumericRules.rangeHolds source rules value := by
  cases rules with
  | mk constant lower upper inside outside =>
    cases lower <;> cases upper <;>
      simp only [NumericRules.rangeHolds, NumericRules.ordered, NumericRules.map, Option.map, NumericRules.lowerHolds,
        NumericRules.upperHolds, ← preserves.less, ← preserves.lessEqual]
    exact Iff.rfl

theorem Preserves.accepts {source : NumericOrder α} {target : NumericOrder β} {f : α → β}
    (preserves : Preserves source target f) (rules : NumericRules α) (value : α) :
    (rules.map f).Accepts target (f value) ↔ rules.Accepts source value := by
  have allowed (values : List α) :
      (∃ constant ∈ values.map f, target.equal (f value) constant = true) ↔
        ∃ constant ∈ values, source.equal value constant = true := by
    constructor
    · rintro ⟨constant, member, same⟩
      obtain ⟨a, inValues, rfl⟩ := List.mem_map.mp member
      exact ⟨a, inValues, (preserves.equal value a).trans same⟩
    · rintro ⟨a, member, same⟩
      exact ⟨f a, List.mem_map.mpr ⟨a, member, rfl⟩, (preserves.equal value a).symm.trans same⟩
  rw [NumericRules.Accepts, preserves.range]
  simp only [NumericRules.map, allowed]
  cases rules with
  | mk constant lower upper inside outside =>
    cases constant <;>
      simp [NumericRules.Accepts, ← preserves.equal]

theorem int32_preserves : Preserves int32 int Int32.toInt := by
  constructor <;> intro a b <;> apply Bool.eq_iff_iff.mpr
  · simp [int32, int, Int32.toInt_inj]
  · simp [int32, int, Int32.lt_iff_toInt_lt]
  · simp [int32, int, Int32.le_iff_toInt_le]

theorem int64_preserves : Preserves int64 int Int64.toInt := by
  constructor <;> intro a b <;> apply Bool.eq_iff_iff.mpr
  · simp [int64, int, Int64.toInt_inj]
  · simp [int64, int, Int64.lt_iff_toInt_lt]
  · simp [int64, int, Int64.le_iff_toInt_le]

theorem uint32_preserves : Preserves uint32 nat UInt32.toNat := by
  constructor <;> intro a b <;> apply Bool.eq_iff_iff.mpr
  · simp [uint32, nat, UInt32.toNat_inj]
  · simp [uint32, nat, UInt32.lt_iff_toNat_lt]
  · simp [uint32, nat, UInt32.le_iff_toNat_le]

theorem uint64_preserves : Preserves uint64 nat UInt64.toNat := by
  constructor <;> intro a b <;> apply Bool.eq_iff_iff.mpr
  · simp [uint64, nat, UInt64.toNat_inj]
  · simp [uint64, nat, UInt64.lt_iff_toNat_lt]
  · simp [uint64, nat, UInt64.le_iff_toNat_le]

end NumericOrder

theorem NumericRules.int32_accepts (rules : NumericRules Int32) (value : Int32) :
    rules.Accepts NumericOrder.int32 value ↔ (rules.map Int32.toInt).Accepts NumericOrder.int value.toInt :=
  (NumericOrder.int32_preserves.accepts rules value).symm

theorem NumericRules.int64_accepts (rules : NumericRules Int64) (value : Int64) :
    rules.Accepts NumericOrder.int64 value ↔ (rules.map Int64.toInt).Accepts NumericOrder.int value.toInt :=
  (NumericOrder.int64_preserves.accepts rules value).symm

theorem NumericRules.uint32_accepts (rules : NumericRules UInt32) (value : UInt32) :
    rules.Accepts NumericOrder.uint32 value ↔ (rules.map UInt32.toNat).Accepts NumericOrder.nat value.toNat :=
  (NumericOrder.uint32_preserves.accepts rules value).symm

theorem NumericRules.uint64_accepts (rules : NumericRules UInt64) (value : UInt64) :
    rules.Accepts NumericOrder.uint64 value ↔ (rules.map UInt64.toNat).Accepts NumericOrder.nat value.toNat :=
  (NumericOrder.uint64_preserves.accepts rules value).symm

end Protovalidate.Schema
