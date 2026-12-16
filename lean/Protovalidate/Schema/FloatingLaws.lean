module

public import Protovalidate.Schema.Meaning
public import Protovalidate.Cel.SourceCompilerNumeric

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source.Compiler

@[simp] theorem double_equal (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) :
    (Primitives.ofCel native).doubleOrder.equal a.toBits b.toBits = Cel.floatEq a b :=
  (Floating.ieee (native := native)).equal a b

@[simp] theorem double_less (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) :
    (Primitives.ofCel native).doubleOrder.less a.toBits b.toBits = decide (a < b) := by
  change (match (Cel.Source.Primitives.doubleNumber a.toBits).compare
      (Cel.Source.Primitives.doubleNumber b.toBits) with | .ok .lt => true | _ => false) = _
  rw [(Floating.ieee (native := native)).order]
  by_cases defined : Cel.floatOrderOk a b = true
  · by_cases forward : a < b
    · simp [defined, forward]
    · by_cases reverse : b < a <;> simp [defined, forward, reverse]
  · have undefined : Cel.floatOrderOk a b = false := Bool.eq_false_iff.mpr defined
    have unordered := (Floating.unordered (native := native) a b undefined).1
    simp [defined, unordered]

@[simp] theorem double_lessEqual (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) :
    (Primitives.ofCel native).doubleOrder.lessEqual a.toBits b.toBits = decide (a ≤ b) := by
  change (match (Cel.Source.Primitives.doubleNumber a.toBits).compare
      (Cel.Source.Primitives.doubleNumber b.toBits) with
      | .ok .lt | .ok .eq => true | _ => false) = _
  rw [(Floating.ieee (native := native)).order]
  by_cases defined : Cel.floatOrderOk a b = true
  · have le := Floating.le_iff (native := native) a b defined
    by_cases forward : a < b
    · have reverse := Floating.asymmetric (native := native) a b forward
      simp [defined, forward, reverse, le]
    · by_cases reverse : b < a <;> simp [defined, forward, reverse, le]
  · have undefined : Cel.floatOrderOk a b = false := Bool.eq_false_iff.mpr defined
    have unordered := (Floating.unordered (native := native) a b undefined).2
    simp [defined, unordered]

@[simp] theorem double_finite (native : Cel.Source.Primitives.Native) [FloatingClassification]
    (value : Float) :
    (Primitives.ofCel native).doubleFinite value.toBits = (!value.isNaN && !value.isInf) := by
  have nan := FloatingClassification.nan value
  have infinite := FloatingClassification.infinite value
  rw [← nan, ← infinite]
  change (match Cel.Source.Primitives.doubleNumber value.toBits with
      | .finite _ _ => true | _ => false) = _
  cases Cel.Source.Primitives.doubleNumber value.toBits <;> rfl

def NumericOrder.float : NumericOrder Float :=
  ⟨Cel.floatEq, (fun a b => decide (a < b)), (fun a b => decide (a ≤ b))⟩

private theorem doubleNumber_roundtrip (native : Cel.Source.Primitives.Native) [Floating native]
    (bits : UInt64) : Cel.Source.Primitives.doubleNumber (Float.ofBits bits).toBits =
      Cel.Source.Primitives.doubleNumber bits := by
  rw [Floating.bits (native := native)]
  unfold Cel.Source.canonicalDouble
  split
  · rename_i h
    obtain ⟨e, m⟩ := h
    change bits.toNat / 4503599627370496 % 2048 = 2047 at e
    change bits.toNat % 4503599627370496 ≠ 0 at m
    change Cel.Source.Primitives.Number.nan = _
    simp [Cel.Source.Primitives.doubleNumber, Cel.Numeric.doubleNumber, e, m,
      Cel.Source.Primitives.Number.ofNumeric]
  · rfl

theorem double_preserves (native : Cel.Source.Primitives.Native) [Floating native] :
    NumericOrder.Preserves (Primitives.ofCel native).doubleOrder NumericOrder.float Float.ofBits := by
  constructor <;> intro a b
  · have equal := double_equal native (Float.ofBits a) (Float.ofBits b)
    simpa only [Primitives.ofCel, doubleNumber_roundtrip native, NumericOrder.float] using equal
  · have less := double_less native (Float.ofBits a) (Float.ofBits b)
    simpa only [Primitives.ofCel, doubleNumber_roundtrip native, NumericOrder.float] using less
  · have lessEqual := double_lessEqual native (Float.ofBits a) (Float.ofBits b)
    simpa only [Primitives.ofCel, doubleNumber_roundtrip native, NumericOrder.float] using lessEqual

theorem NumericRules.double_accepts (native : Cel.Source.Primitives.Native) [Floating native]
    (rules : NumericRules UInt64) (bits : UInt64) :
    (rules.map Float.ofBits).Accepts NumericOrder.float (Float.ofBits bits) ↔
      rules.Accepts (Primitives.ofCel native).doubleOrder bits :=
  (double_preserves native).accepts rules bits

@[simp] theorem float_bits (native : Cel.Source.Primitives.Native) [Floating native] (bits : UInt64) :
    (Float.ofBits bits).toBits = Cel.Source.canonicalDouble bits := Floating.bits (native := native) bits

theorem double_equal_right_bits (native : Cel.Source.Primitives.Native) [Floating native]
    (value : Float) (bits : UInt64) :
    (Primitives.ofCel native).doubleOrder.equal value.toBits bits = Cel.floatEq value (Float.ofBits bits) := by
  simpa only [Primitives.ofCel, doubleNumber_roundtrip native] using double_equal native value (Float.ofBits bits)

theorem double_less_right_bits (native : Cel.Source.Primitives.Native) [Floating native]
    (value : Float) (bits : UInt64) :
    (Primitives.ofCel native).doubleOrder.less value.toBits bits = decide (value < Float.ofBits bits) := by
  simpa only [Primitives.ofCel, doubleNumber_roundtrip native] using double_less native value (Float.ofBits bits)

theorem double_less_left_bits (native : Cel.Source.Primitives.Native) [Floating native]
    (bits : UInt64) (value : Float) :
    (Primitives.ofCel native).doubleOrder.less bits value.toBits = decide (Float.ofBits bits < value) := by
  simpa only [Primitives.ofCel, doubleNumber_roundtrip native] using double_less native (Float.ofBits bits) value

theorem double_lessEqual_right_bits (native : Cel.Source.Primitives.Native) [Floating native]
    (value : Float) (bits : UInt64) :
    (Primitives.ofCel native).doubleOrder.lessEqual value.toBits bits = decide (value ≤ Float.ofBits bits) := by
  simpa only [Primitives.ofCel, doubleNumber_roundtrip native] using double_lessEqual native value (Float.ofBits bits)

theorem double_lessEqual_left_bits (native : Cel.Source.Primitives.Native) [Floating native]
    (bits : UInt64) (value : Float) :
    (Primitives.ofCel native).doubleOrder.lessEqual bits value.toBits = decide (Float.ofBits bits ≤ value) := by
  simpa only [Primitives.ofCel, doubleNumber_roundtrip native] using double_lessEqual native (Float.ofBits bits) value

@[simp] theorem float_guard_less (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) : (Cel.floatOrderOk a b = true ∧ a < b) ↔ a < b := by
  constructor
  · exact And.right
  · intro less
    refine ⟨?_, less⟩
    cases defined : Cel.floatOrderOk a b
    · exact False.elim ((Floating.unordered (native := native) a b defined).1 less)
    · rfl

@[simp] theorem float_guard_lessEqual (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) : (Cel.floatOrderOk a b = true ∧ a ≤ b) ↔ a ≤ b := by
  constructor
  · exact And.right
  · intro less
    refine ⟨?_, less⟩
    cases defined : Cel.floatOrderOk a b
    · exact False.elim ((Floating.unordered (native := native) a b defined).2 less)
    · rfl

@[simp] theorem float_guard_greater (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) : (Cel.floatOrderOk a b = true ∧ a > b) ↔ a > b := by
  rw [float_order_guard_symm]
  exact float_guard_less native b a

@[simp] theorem float_guard_greaterEqual (native : Cel.Source.Primitives.Native) [Floating native]
    (a b : Float) : (Cel.floatOrderOk a b = true ∧ a ≥ b) ↔ a ≥ b := by
  rw [float_order_guard_symm]
  exact float_guard_lessEqual native b a

end Protovalidate.Schema
