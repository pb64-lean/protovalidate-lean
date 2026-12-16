module

public import Protovalidate.Cel.SourceFloatModel
import all Init.Data.SInt.Float

@[expose] public section

namespace Cel.Source.Binary64

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat Primitives

private theorem shift_mantissa (m : ExtendedMantissa) (n : Nat) :
    (m >>> n).mantissa = m.mantissa / 2 ^ n := by
  change (Nat.repeat ExtendedMantissa.shiftRightOne n m).mantissa = _
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => rw [Nat.repeat, ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The model discards fractional bits before applying the sign. This is
exactly truncating division on the signed numerator of the source ratio. -/
private theorem truncate_ratio (s : Sign) (m : Nat) (e : Int) :
    roundToInt s m e = (s.apply (numerator m e)).tdiv (denominator e) := by
  have shift : (0 - (e - (e.toNat : Int))).toNat = (-e).toNat := by omega
  simp only [roundToInt, decreaseExponent, shiftToExponent, Int.sub_zero, shift, shift_mantissa,
    ExtendedMantissa.ofMantissaAndAccuracy, Nat.shiftLeft_eq, numerator, denominator]
  cases s <;> simp only [Sign.apply, Int.neg_tdiv, Int.ofNat_tdiv]

private theorem signed_bounds {n : Int} {d : Nat} (hd : 0 < d)
    (h : -9223372036854775808 * (d : Int) < n ∧ n < 9223372036854775808 * (d : Int)) :
    (Int64.ofIntClamp (n.tdiv d)).toInt = n.tdiv d := by
  have bound : (n.tdiv d).natAbs < 2^63 := by
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  apply Int64.toInt_ofIntClamp
  · rw [Int64.toInt_minValue]; omega
  · rw [Int64.toInt_maxValue]; omega

private theorem unsigned_bounds {n : Int} {d : Nat} (hd : 0 < d)
    (h : 0 ≤ n ∧ n < 18446744073709551616 * (d : Int)) :
    (UInt64.ofNatClamp (n.tdiv d).toNat).toNat = n.toNat / d := by
  have bound : n.toNat / d < UInt64.size := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    change n.toNat < 18446744073709551616 * d
    omega
  have val : (n.tdiv d).toNat = n.toNat / d := by
    rw [← Int.toNat_of_nonneg h.1]
    rw [← Int.ofNat_tdiv, Int.toNat_natCast, Int.toNat_natCast]
  rw [val, UInt64.toNat_ofNatClamp_of_lt bound]

private theorem finite_facts {x : Float} {n : Int} {d : Nat}
    (finite : doubleNumber x.toBits = .finite n d) :
    0 < d ∧ x.isNaN = false ∧ x.isInf = false ∧ (0.0 ≤ x ↔ 0 ≤ n) ∧
    Cel.toInt x = Int64.ofIntClamp (n.tdiv d) ∧
    Cel.toUInt x = UInt64.ofNatClamp (n.tdiv d).toNat := by
  rw [number] at finite
  change 0 < d ∧ x.toModel.unpack.isNaN = false ∧ x.toModel.unpack.isInf = false ∧
    (UnpackedFloat.le (.zero .positive) x.toModel.unpack = true ↔ 0 ≤ n) ∧
    x.toModel.unpack.toInt64 = _ ∧ x.toModel.unpack.toUInt64 = _
  cases u : x.toModel.unpack with
  | notANumber => rw [u] at finite; contradiction
  | infinity s => cases s <;> rw [u] at finite <;> contradiction
  | zero s =>
    rw [u, observe] at finite
    cases finite
    rw [Int.zero_tdiv]
    exact ⟨Nat.pow_pos (by decide), rfl, rfl, by cases s <;> decide, rfl, rfl⟩
  | finite s m e pos =>
    rw [u, observe] at finite
    cases finite
    refine ⟨Nat.pow_pos (by decide), rfl, rfl, ?_, ?_, ?_⟩
    · have positive : 0 < numerator m e := Nat.mul_pos pos (Nat.pow_pos (by decide))
      cases s
      · change false = true ↔ 0 ≤ -(numerator m e : Int)
        simp only [Bool.false_eq_true, false_iff]; omega
      · change true = true ↔ 0 ≤ (numerator m e : Int)
        simp
    · simp only [UnpackedFloat.toInt64, UnpackedFloat.toInt, truncate_ratio]
    · simp only [UnpackedFloat.toUInt64, UnpackedFloat.toInt, truncate_ratio]

private theorem nonfinite {x : Float}
    (h : ∀ n d, doubleNumber x.toBits ≠ .finite n d) :
    Cel.toIntOk x = false ∧ Cel.toUIntOk x = false := by
  have no : (!x.isNaN && !x.isInf) = false := by
    simp only [number] at h
    change (!x.toModel.unpack.isNaN && !x.toModel.unpack.isInf) = false
    cases u : x.toModel.unpack <;> rw [u] at h
    · rfl
    · rfl
    · exact False.elim (h _ _ rfl)
    · exact False.elim (h _ _ rfl)
  simp only [Cel.toIntOk, Cel.IntConversionOk.valid, Cel.toUIntOk, Cel.UIntConversionOk.valid,
    no, Bool.false_and, and_self]

private theorem finite_lt {a b : Float} {m n : Int} {d e : Nat}
    (left : doubleNumber a.toBits = .finite m d)
    (right : doubleNumber b.toBits = .finite n e) :
    a < b ↔ m * (e : Int) < n * (d : Int) := by
  have h := order a b
  rw [left, right, Number.compare] at h
  rw [← Int.compare_eq_lt]
  split at h
  · rw [Except.ok.inj h]
    split
    · exact iff_of_true ‹a < b› rfl
    · split <;> simp [‹¬ a < b›]
  · contradiction

private theorem lower : doubleNumber (-9223372036854775808.0 : Float).toBits =
    .finite (-9223372036854775808) 1 := by rfl
private theorem upper : doubleNumber (9223372036854775808.0 : Float).toBits =
    .finite 9223372036854775808 1 := by rfl
private theorem upperUnsigned : doubleNumber (18446744073709551616.0 : Float).toBits =
    .finite 18446744073709551616 1 := by rfl

theorem toInt (x : Float) : intConversion (.double x.toBits) =
    signedResult (if Cel.toIntOk x then some (Cel.toInt x).toInt else none) := by
  rw [intConversion]
  cases hx : doubleNumber x.toBits with
  | finite n d =>
    obtain ⟨hd, nan, inf, _, val, _⟩ := finite_facts hx
    have guard : Cel.toIntOk x = true ↔
        -9223372036854775808 * (d : Int) < n ∧ n < 9223372036854775808 * (d : Int) := by
      simp [Cel.toIntOk, Cel.IntConversionOk.valid, nan, inf, finite_lt lower hx, finite_lt hx upper]
    simp only [guard, val]
    split
    · rename_i bound
      rw [signed_bounds hd bound]
      rfl
    · rfl
  | _ =>
    have invalid := (nonfinite (x := x) (by simp [hx])).1
    rw [invalid]
    rfl

theorem toUInt (x : Float) : uintConversion (.double x.toBits) =
    unsignedResult (if Cel.toUIntOk x then some (Cel.toUInt x).toNat else none) := by
  rw [uintConversion]
  cases hx : doubleNumber x.toBits with
  | finite n d =>
    obtain ⟨hd, nan, inf, pos, _, val⟩ := finite_facts hx
    have guard : Cel.toUIntOk x = true ↔
        0 ≤ n ∧ n < 18446744073709551616 * (d : Int) := by
      simp [Cel.toUIntOk, Cel.UIntConversionOk.valid, nan, inf, pos, finite_lt hx upperUnsigned]
    simp only [guard, val]
    split
    · rename_i bound
      rw [unsigned_bounds hd bound]
      rfl
    · rfl
  | _ =>
    have invalid := (nonfinite (x := x) (by simp [hx])).2
    rw [invalid]
    rfl

end Cel.Source.Binary64
