module

public import Protovalidate.Schema.FloatingLaws
import Protovalidate.Cel.SourceFloatModel

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source.Primitives Cel.Source.Compiler

set_option exponentiation.threshold 2048 in
private theorem finite_equal_zero (numerator : Int) (denominator : Nat) :
    (Number.finite numerator denominator).equal (doubleNumber 0) = decide (numerator = 0) := by
  change (compare (numerator * ((2 ^ 1074 : Nat) : Int)) (0 * (denominator : Int)) == Ordering.eq) =
    decide (numerator = 0)
  apply Bool.eq_iff_iff.mpr
  simp [Int.mul_eq_zero]

theorem double_equal_zero_bits (bits : UInt64) :
    (doubleNumber bits).equal (doubleNumber 0) =
      decide (bits.toNat % 9223372036854775808 = 0) := by
  have parts : bits.toNat % 9223372036854775808 = 0 ↔
      bits.toNat / 4503599627370496 % 2048 = 0 ∧
      bits.toNat % 4503599627370496 = 0 := by omega
  rw [doubleNumber, Cel.Numeric.doubleNumber]
  dsimp only
  split
  · rename_i infinite
    have nonzero : bits.toNat % 9223372036854775808 ≠ 0 := by omega
    split
    · simp only [Number.ofNumeric, Number.equal, Number.compare, nonzero, decide_false]
    · split <;> simp only [Number.ofNumeric, Number.equal, Number.compare, doubleNumber,
        Cel.Numeric.doubleNumber, UInt64.toNat_ofNat, Nat.zero_div, Nat.zero_mod,
        bne_self_eq_false, ite_true, nonzero, decide_false] <;> rfl
  · simp only [Number.ofNumeric, finite_equal_zero]
    have powerNonzero : ∀ n : Nat, (2 : Int) ^ n ≠ 0 := fun n => Int.pow_ne_zero (by decide)
    by_cases exponentZero : bits.toNat / 4503599627370496 % 2048 = 0
    · simp only [exponentZero, ite_true, show ¬(0 : Int) ≤ -1074 by decide, ite_false]
      split <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [decide_eq_true_eq, Int.neg_eq_zero, Int.natCast_eq_zero] <;> omega
    · have nonzero : bits.toNat % 9223372036854775808 ≠ 0 := by omega
      simp only [exponentZero, ite_false, nonzero, decide_false]
      split <;> split <;>
        simp [Int.neg_eq_zero, Int.mul_eq_zero, powerNonzero] <;> omega

@[simp] theorem nonzero_float (value : Float) :
    nonzero (.double value.toBits) = !(Cel.floatEq value (Float.ofBits 0)) := by
  rw [← Cel.Source.Binary64.equal, show (Float.ofBits 0).toBits = 0 by rfl, double_equal_zero_bits]
  rfl

@[simp] theorem float_isZero (native : Cel.Source.Primitives.Native) [Floating native]
    (value : Float) : IsZero (Cel.Source.reflect value) ↔
      Cel.floatEq value (Float.ofBits 0) = true := by
  have equal := double_equal_zero_bits value.toBits
  rw [show (0 : UInt64) = (Float.ofBits 0).toBits by rfl] at equal
  rw [(Floating.ieee (native := native)).equal] at equal
  change value.toBits.toNat % 9223372036854775808 = 0 ↔ _
  rw [equal]
  simp only [decide_eq_true_eq]

@[simp] theorem float32_isZero (native : Cel.Source.Primitives.Native) [Floating native]
    (value : Float32) : IsZero (Cel.Source.reflect value) ↔
      Cel.floatEq value.toFloat (Float.ofBits 0) = true :=
  float_isZero native value.toFloat

end Protovalidate.Schema
