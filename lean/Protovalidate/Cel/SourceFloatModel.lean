module

public import Protovalidate.Cel.SourcePrimitives
public import Protovalidate.Cel

@[expose] public section

namespace Cel.Source.Binary64

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat Primitives

/-! The primitive semantics decodes binary64 to exact ratios. Relate it to
Lean's unpacked model without assuming a correspondence between native
comparisons and source validation. -/

private theorem append_nat (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2^m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem components (b : BitVec 64) :
    packComponents .binary64 (.ofBitVec (unpackSign (spec := .binary64) b))
      (unpackExponent b) (unpackMantissa b) = b := by
  apply BitVec.eq_of_toNat_eq
  have sig (x : BitVec 1) : (Sign.ofBitVec x).toBitVec = x := by
    simp only [Sign.ofBitVec]
    split
    · subst x; rfl
    · apply BitVec.eq_of_toNat_eq
      change 1 = x.toNat
      have := x.isLt
      have : x.toNat ≠ 0 := fun h => ‹x ≠ 0#1› (BitVec.eq_of_toNat_eq h)
      omega
  simp only [packComponents, sig, append_nat, unpackSign, unpackExponent, unpackMantissa,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := b.isLt
  change (b.toNat / 2^63 % 2 * 2^11 + b.toNat / 2^52 % 2^11) * 2^52 +
    b.toNat / 1 % 2^52 = b.toNat
  omega

private theorem pack_fields (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    (pack .binary64
      (if e = -1#11 then
        if m = 0#52 then .infinity s else .notANumber
      else if e = 0#11 then
        if h : m = 0#52 then .zero s
        else .finite s m.toNat (e.toNat - (1075 : Int) + 1)
          (by simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero])
      else .finite s (1#1 ++ m).toNat (e.toNat - (1075 : Int)) (by rw [append_nat]; change 0 < 1 * 2^52 + _; omega))) =
      if e = -1#11 ∧ m ≠ 0#52 then packedNaN .binary64 else packComponents .binary64 s e m := by
  by_cases te : e = -1#11
  · subst e
    by_cases tm : m = 0#52
    · subst m; rfl
    · simp [tm, pack]
  have ee : e.toNat ≠ 2047 := fun h => te (BitVec.eq_of_toNat_eq h)
  have bound := e.isLt
  have mb := m.isLt
  by_cases ze : e = 0#11
  · subst e
    by_cases zm : m = 0#52
    · subst m; rfl
    · have log : m.toNat.log2 < 52 :=
        (Nat.log2_lt (fun h => zm (BitVec.eq_of_toNat_eq h))).mpr mb
      simp only [te, zm, false_and, ↓reduceIte, ↓reduceDIte, pack]
      split
      · contradiction
      split
      · rename_i h
        change m.toNat.log2 + 1 = 53 at h
        omega
      · simp
  · have val : (1#1 ++ m).toNat = 2^52 + m.toNat := by
      rw [append_nat]; rfl
    have log : (1#1 ++ m).toNat.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr (by omega)
    have bias : (e.toNat - (1075 : Int) + 1023 + 52).toNat = e.toNat := by omega
    simp only [te, ze, false_and, ↓reduceIte, pack, log]
    have bias' : (e.toNat - (1075 : Int) + (Float.Model.Format.binary64.exponentBias : Int) +
        (Float.Model.Format.binary64.mantissaBitsWithoutImplicit : Int)).toNat = e.toNat := bias
    rw [bias']
    split
    · rename_i h
      change 2^11 ≤ e.toNat + 1 at h
      omega
    split
    · rw [BitVec.ofNat_toNat]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, val]
      change (2 ^ 52 + m.toNat) % 2^52 = m.toNat
      omega
    · contradiction

private theorem nan_condition (b : UInt64) :
    nanBits b ↔ unpackExponent (spec := .binary64) b.toBitVec = -1#11 ∧
      unpackMantissa (spec := .binary64) b.toBitVec ≠ 0#52 := by
  unfold nanBits unpackExponent unpackMantissa
  simp only [Ne, ← BitVec.toNat_inj]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt64.toNat_toBitVec]
  change _ ↔ b.toNat / 2^52 % 2048 = 2047 ∧ ¬ b.toNat / 1 % 2^52 = 0
  simp

/-- Repacking a raw bit pattern preserves normal and subnormal numbers,
both signed zeros and infinities. All NaN payloads map to positive quiet NaN. -/
theorem float_bits (b : UInt64) : (Float.ofBits b).toBits = canonicalDouble b := by
  apply UInt64.toBitVec_inj.mp
  change pack .binary64 (unpack .binary64 b.toBitVec) = _
  unfold unpack
  have fields := pack_fields (Sign.ofBitVec (unpackSign (spec := .binary64) b.toBitVec))
    (unpackExponent (spec := .binary64) b.toBitVec) (unpackMantissa (spec := .binary64) b.toBitVec)
  refine fields.trans ?_
  simp only [components, canonicalDouble, nan_condition]
  split <;> rfl

private theorem canonical (x : Float) : canonicalDouble x.toBits = x.toBits := by
  unfold canonicalDouble
  split
  · rename_i h
    obtain ⟨e, m⟩ := (nan_condition _).mp h
    exact UInt64.toBitVec_inj.mp (x.toModel.valid.eq_packedNaN e m).symm
  · rfl

theorem of_bits (x : Float) : Float.ofBits x.toBits = x := by
  have bits := (float_bits x.toBits).trans (canonical x)
  have inj : ∀ a b : Float, a.toBits = b.toBits → a = b := by
    rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ (h : a = b)
    subst b; rfl
  exact inj _ _ bits

private theorem flip (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    packComponents .binary64 (-s) e m =
      packComponents .binary64 s e m ^^^ (1#1 ++ 0#11 ++ 0#52) := by
  unfold packComponents
  rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_zero, BitVec.xor_zero]
  cases s <;> rfl

private theorem pack_neg (x : UnpackedFloat) :
    pack .binary64 x.neg = if x.isNaN then packedNaN .binary64
      else pack .binary64 x ^^^ (1#1 ++ 0#11 ++ 0#52) := by
  cases x with
  | notANumber => rfl
  | infinity s => exact flip _ _ _
  | zero s => exact flip _ _ _
  | finite s m e h =>
    simp only [UnpackedFloat.neg, pack, isNaN, Bool.false_eq_true, ↓reduceIte]
    split
    · exact flip _ _ _
    · split <;> exact flip _ _ _

theorem neg (x : Float) : negateDouble x.toBits = (-x).toBits := by
  have isNaN : x.toModel.unpack.isNaN = true ↔ nanBits x.toBits := by
    rw [nan_condition]
    unfold Float.Model.unpack unpack
    change _ ↔ unpackExponent (spec := .binary64) x.toModel.toBits.toBitVec = _ ∧
      unpackMantissa (spec := .binary64) x.toModel.toBits.toBitVec ≠ _
    dsimp only
    split <;> split <;> try split
    all_goals simp_all [isNaN]
  have roundtrip : pack .binary64 x.toModel.unpack = x.toBits.toBitVec :=
    congrArg (fun a : Float => a.toBits.toBitVec) (of_bits x)
  apply UInt64.toBitVec_inj.mp
  change _ = pack .binary64 x.toModel.unpack.neg
  simp only [pack_neg, isNaN, roundtrip]
  unfold negateDouble
  split <;> rfl

def numerator (m : Nat) (e : Int) := m * 2^e.toNat
def denominator (e : Int) : Nat := 2^(-e).toNat

def observe : UnpackedFloat → Number
  | .notANumber => .nan
  | .infinity .negative => .negativeInfinity
  | .infinity .positive => .positiveInfinity
  | .zero _ => .finite 0 (denominator (-1074))
  | .finite s m e _ => .finite (s.apply (numerator m e)) (denominator e)

def bounded (m : Nat) (e : Int) : Prop :=
  m < 2^53 ∧ -1074 ≤ e ∧ (e = -1074 ∨ 2^52 ≤ m)

def normalized : UnpackedFloat → Prop
  | .finite _ m e _ => bounded m e
  | _ => True

private theorem finite_observe (bits : UInt64) (m : Nat) (e : Int) :
    (let n := if 0 ≤ e then m * 2^e.toNat else m
     let d := if 0 ≤ e then 1 else 2^(-e).toNat
     Number.finite (if bits.toNat / 2^63 != 0 then -(n : Int) else n) d) =
    .finite ((Sign.ofBitVec (unpackSign (spec := .binary64) bits.toBitVec)).apply
      (numerator m e)) (denominator e) := by
  have sign : unpackSign (spec := .binary64) bits.toBitVec = 0#1 ↔ bits.toNat / 2^63 = 0 := by
    rw [← BitVec.toNat_inj, unpackSign, BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec,
      Nat.shiftRight_eq_div_pow]
    have := bits.toNat_lt
    change bits.toNat / 2^63 % 2 = 0 ↔ _
    omega
  have n : (if 0 ≤ e then m * 2^e.toNat else m) = numerator m e := by
    split
    · rfl
    · simp [numerator, show e.toNat = 0 by omega]
  have d : (if 0 ≤ e then 1 else 2^(-e).toNat) = denominator e := by
    split
    · simp [denominator, show (-e).toNat = 0 by omega]
    · rfl
  dsimp only
  rw [n,d]
  by_cases h : bits.toNat / 2^63 = 0 <;> simp [Sign.ofBitVec, sign, h, Sign.apply]

/-- Interpret the model's sign, significand and exponent as an exact ratio
and recover the bounds needed to compare normalized magnitudes. -/
theorem decode (bits : UInt64) :
    doubleNumber bits = observe (unpack .binary64 bits.toBitVec) ∧
    normalized (unpack .binary64 bits.toBitVec) := by
  let e : BitVec 11 := unpackExponent (spec := .binary64) bits.toBitVec
  let m : BitVec 52 := unpackMantissa (spec := .binary64) bits.toBitVec
  let s := Sign.ofBitVec (unpackSign (spec := .binary64) bits.toBitVec)
  have ev : bits.toNat / 4503599627370496 % 2048 = e.toNat := by
    unfold e unpackExponent
    rw [BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    rfl
  have mv : bits.toNat % 4503599627370496 = m.toNat := by
    unfold m unpackMantissa
    rw [BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    simp
  have sign : s = if bits.toNat / 9223372036854775808 != 0 then .negative else .positive := by
    unfold s Sign.ofBitVec
    simp only [← BitVec.toNat_inj, unpackSign, BitVec.extractLsb'_toNat, UInt64.toNat_toBitVec,
      Nat.shiftRight_eq_div_pow]
    change (if bits.toNat / 2^63 % 2 = 0 then _ else _) = _
    have := bits.toNat_lt
    simp only [bne_iff_ne]
    split <;> split <;> first | rfl | omega
  have inf : e.toNat = 2047 ↔ e = -1#11 := by rw [← BitVec.toNat_inj]; rfl
  have ez : e.toNat = 0 ↔ e = 0#11 := by rw [← BitVec.toNat_inj]; rfl
  have mz : m.toNat = 0 ↔ m = 0#52 := by rw [← BitVec.toNat_inj]; rfl
  rw [doubleNumber, Cel.Numeric.doubleNumber, unpack]
  dsimp only
  rw [ev, mv]
  simp only [show unpackExponent (spec := .binary64) bits.toBitVec = e from rfl,
    show unpackMantissa (spec := .binary64) bits.toBitVec = m from rfl,
    show Sign.ofBitVec (unpackSign (spec := .binary64) bits.toBitVec) = s from rfl]
  simp only [inf, ez]
  split
  · by_cases hm : m = 0#52
    · simp only [hm, show (0#52).toNat = 0 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sign]
      split <;> exact ⟨rfl, trivial⟩
    · have mn := mt mz.mp hm
      simp only [show (m.toNat != 0) = true from bne_iff_ne.mpr mn, hm, ↓reduceIte]
      exact ⟨rfl, trivial⟩
  · have mb := m.isLt
    by_cases he : e = 0#11
    · simp only [he, ↓reduceIte]
      by_cases hm : m = 0#52
      · simp only [hm, ↓reduceDIte]
        split <;> exact ⟨rfl, trivial⟩
      · simp only [hm, ↓reduceDIte]
        exact ⟨finite_observe bits m.toNat (-1074), show bounded m.toNat (-1074) by
          unfold bounded; omega⟩
    · simp only [he, ↓reduceIte]
      have me : (1#1 ++ m).toNat = m.toNat + 4503599627370496 := by
        rw [append_nat, Nat.add_comm]; rfl
      have z : e.toNat ≠ 0 := mt ez.mp he
      rw [observe, normalized, me]
      exact ⟨finite_observe bits (m.toNat + 4503599627370496) (e.toNat - (1075 : Int)),
        show bounded (m.toNat + 4503599627370496) (e.toNat - (1075 : Int)) by
          unfold bounded; omega⟩

theorem number (x : Float) : doubleNumber x.toBits = observe x.toModel.unpack :=
  (decode x.toBits).1

/-- A larger exponent implies a larger magnitude. The upper mantissa
is normal because only the smallest exponent admits subnormals. -/
private theorem cross_lt {m n : Nat} {e f : Int} (hm : bounded m e) (hn : bounded n f)
    (lt : e < f) : numerator m e * denominator f < numerator n f * denominator e := by
  unfold bounded at hm hn
  have lower : 2^52 ≤ n := by omega
  unfold numerator denominator
  rw [Nat.mul_assoc, Nat.mul_assoc n, ← Nat.pow_add, ← Nat.pow_add]
  have next : 2^(e.toNat + (-f).toNat + 1) ≤ 2^(f.toNat + (-e).toNat) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul lower next)
  rw [Nat.pow_succ 2 (e.toNat + (-f).toNat), Nat.mul_comm _ 2, ← Nat.mul_assoc]
  exact (Nat.mul_lt_mul_right (Nat.pow_pos (by decide))).mpr hm.1

private theorem cross_positive {m : Nat} (h : 0 < m) (e f : Int) :
    0 < (numerator m e : Int) * denominator f :=
  Int.mul_pos (Int.natCast_pos.mpr (Nat.mul_pos h (Nat.pow_pos (by decide))))
    (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))

private theorem cross_compare {m n : Nat} {e f : Int} (hm : bounded m e) (hn : bounded n f) :
    compare ((numerator m e : Int) * denominator f) ((numerator n f : Int) * denominator e) =
      (compare e f).then (compare m n) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  rcases Int.lt_trichotomy e f with lt | rfl | gt
  · rw [Int.compare_eq_lt.mpr lt]
    exact Int.compare_eq_lt.mpr (Int.ofNat_lt.mpr (cross_lt hm hn lt))
  · rw [Int.compare_eq_eq.mpr rfl]
    unfold numerator
    rw [Nat.mul_assoc, Nat.mul_assoc n]
    have pos : 0 < 2^e.toNat * denominator e :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rcases Nat.lt_trichotomy m n with lt | rfl | gt
    · rw [Nat.compare_eq_lt.mpr lt]
      exact Int.compare_eq_lt.mpr (Int.ofNat_lt.mpr ((Nat.mul_lt_mul_right pos).mpr lt))
    · rw [Nat.compare_eq_eq.mpr rfl]
      exact Int.compare_eq_eq.mpr rfl
    · rw [Nat.compare_eq_gt.mpr gt]
      exact Int.compare_eq_gt.mpr (Int.ofNat_lt.mpr ((Nat.mul_lt_mul_right pos).mpr gt))
  · rw [Int.compare_eq_gt.mpr gt]
    exact Int.compare_eq_gt.mpr (Int.ofNat_lt.mpr (cross_lt hn hm gt))

private theorem compare_neg (a b : Int) : compare (-a) (-b) = (compare a b).swap := by
  rcases Int.lt_trichotomy a b with lt | rfl | gt
  · rw [Int.compare_eq_lt.mpr lt]
    exact Int.compare_eq_gt.mpr (Int.neg_lt_neg lt)
  · rw [Int.compare_eq_eq.mpr (rfl : a = a)]
    exact Int.compare_eq_eq.mpr rfl
  · rw [Int.compare_eq_gt.mpr gt]
    exact Int.compare_eq_lt.mpr (Int.neg_lt_neg gt)

set_option exponentiation.threshold 2048 in
private theorem compare_observe (a b : UnpackedFloat) (ha : normalized a) (hb : normalized b) :
    (observe a).compare (observe b) = toExcept (a.compare b) .invalidFormat := by
  cases a <;> cases b
  all_goals try cases ‹Sign›
  all_goals try cases ‹Sign›
  all_goals simp only [observe, Number.compare, Sign.apply, Int.neg_mul, Int.zero_mul,
    UnpackedFloat.compare, toExcept, Except.ok.injEq]
  all_goals
    first | exact cross_compare ha hb
          | rw [compare_neg, cross_compare ha hb]
          | apply Int.compare_eq_lt.mpr
          | apply Int.compare_eq_gt.mpr
          | rfl
  all_goals
    first | exact cross_positive (by assumption) _ _
          | apply Int.neg_neg_of_pos; exact cross_positive (by assumption) _ _
          | exact Int.lt_trans (Int.neg_neg_of_pos (cross_positive (by assumption) _ _))
              (cross_positive (by assumption) _ _)

private theorem swap (a b : UnpackedFloat) : b.compare a = (a.compare b).map Ordering.swap := by
  cases a <;> cases b
  all_goals try cases ‹Sign›
  all_goals try cases ‹Sign›
  all_goals simp only [UnpackedFloat.compare, Option.map_some, Ordering.swap_then, Int.compare_swap,
    Nat.compare_swap] <;> rfl

private theorem defined (a b : UnpackedFloat) :
    (!a.isNaN && !b.isNaN) = (a.compare b).isSome := by
  cases a <;> cases b
  all_goals try cases ‹Sign›
  all_goals try cases ‹Sign›
  all_goals rfl

theorem lt_iff (a b : Float) : a < b ↔ a.toModel.unpack.compare b.toModel.unpack = some .lt := by
  change decide (a.toModel.unpack.lt b.toModel.unpack = true) = true ↔ _
  simp [UnpackedFloat.lt]

theorem le_iff (a b : Float) : a ≤ b ↔
    (a.toModel.unpack.compare b.toModel.unpack).any Ordering.isLE = true := by
  change decide (a.toModel.unpack.le b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_eq]; rfl

theorem ordered (a b : Float) : Cel.floatOrderOk a b =
    (a.toModel.unpack.compare b.toModel.unpack).isSome := defined _ _

theorem compare (a b : Float) :
    (doubleNumber a.toBits).compare (doubleNumber b.toBits) =
      toExcept (a.toModel.unpack.compare b.toModel.unpack) .invalidFormat := by
  rw [number, number]
  exact compare_observe _ _ (decode a.toBits).2 (decode b.toBits).2

theorem order (a b : Float) :
    (doubleNumber a.toBits).compare (doubleNumber b.toBits) =
      if Cel.floatOrderOk a b then
        .ok (if a < b then .lt else if b < a then .gt else .eq)
      else .error .invalidFormat := by
  simp only [compare, ordered, lt_iff, swap a.toModel.unpack b.toModel.unpack]
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

theorem equal (a b : Float) :
    (doubleNumber a.toBits).equal (doubleNumber b.toBits) = Cel.floatEq a b := by
  rw [Number.equal, compare]
  change _ = (a.toModel.unpack.compare b.toModel.unpack == some .eq)
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

theorem asymmetric (a b : Float) : a < b → ¬ b < a := by
  rw [lt_iff, lt_iff, swap a.toModel.unpack b.toModel.unpack]
  intro h
  simp [h]

theorem le_iff_not_lt (a b : Float) : Cel.floatOrderOk a b = true → (a ≤ b ↔ ¬ b < a) := by
  rw [ordered, le_iff, lt_iff, swap a.toModel.unpack b.toModel.unpack]
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => simp
  | some o => cases o <;> decide

theorem unordered (a b : Float) : Cel.floatOrderOk a b = false → ¬ a < b ∧ ¬ a ≤ b := by
  rw [ordered, lt_iff, le_iff]
  cases a.toModel.unpack.compare b.toModel.unpack <;> simp

end Cel.Source.Binary64
