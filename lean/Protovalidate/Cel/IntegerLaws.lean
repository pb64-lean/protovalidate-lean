module

public import Protovalidate.Cel.Integer
public import Protovalidate.Cel

public section

namespace Cel.Semantics.Signed64

private theorem range_guard (a : Int) : Cel.int64Range a = inRange a := rfl

private theorem bmod_of_inRange {a : Int} (h : inRange a = true) :
    a.bmod (2 ^ 64) = a := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Int.bmod_eq_of_le <;> omega

theorem size_preserves (n : Nat) :
    (if n < 9223372036854775808 then some (Int64.ofNat n).toInt else none) = checked n := by
  by_cases h : n < 9223372036854775808
  · have hr : inRange n = true := by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [checked, hr, h, Int64.toInt_ofNat', bmod_of_inRange hr, Int64.size]
  · have hr : inRange n = false := by
      simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [checked, hr, h]

theorem add_preserves (a b : Int64) :
    (if Cel.addOk a b then some (a + b).toInt else none) = add a.toInt b.toInt := by
  change (if Cel.int64Range (a.toInt + b.toInt) then some (a + b).toInt else none) = _
  rw [range_guard]
  by_cases h : inRange (a.toInt + b.toInt) = true
  · simp [add, checked, h, Int64.toInt_add, bmod_of_inRange h]
  · simp [add, checked, h]

theorem sub_preserves (a b : Int64) :
    (if Cel.subOk a b then some (a - b).toInt else none) = sub a.toInt b.toInt := by
  change (if Cel.int64Range (a.toInt - b.toInt) then some (a - b).toInt else none) = _
  rw [range_guard]
  by_cases h : inRange (a.toInt - b.toInt) = true
  · simp [sub, checked, h, Int64.toInt_sub, bmod_of_inRange h]
  · simp [sub, checked, h]

theorem mul_preserves (a b : Int64) :
    (if Cel.mulOk a b then some (a * b).toInt else none) = mul a.toInt b.toInt := by
  change (if Cel.int64Range (a.toInt * b.toInt) then some (a * b).toInt else none) = _
  rw [range_guard]
  by_cases h : inRange (a.toInt * b.toInt) = true
  · simp [mul, checked, h, Int64.toInt_mul, bmod_of_inRange h]
  · simp [mul, checked, h]

theorem neg_preserves (a : Int64) :
    (if Cel.negOk a then some (-a).toInt else none) = neg a.toInt := by
  change (if Cel.int64Range (-a.toInt) then some (-a).toInt else none) = _
  rw [range_guard]
  by_cases h : inRange (-a.toInt) = true
  · simp [neg, checked, h, Int64.toInt_neg, bmod_of_inRange h]
  · simp [neg, checked, h]

private theorem division_guard (a b : Int64) :
    Cel.divOk a b = divisionDefined a.toInt b.toInt := by
  change (b != 0 && !(a == Int64.minValue && b == -1)) = _
  simp only [divisionDefined]
  have hzero : (b == 0) = (b.toInt == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by simp [h], fun h => Int64.toInt_inj.mp (by simpa using h)⟩
  have hmin : (a == Int64.minValue) = (a.toInt == -9223372036854775808) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by simp [h], fun h => Int64.toInt_inj.mp (by simpa using h)⟩
  have hneg : (b == -1) = (b.toInt == -1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by simp [h], fun h => Int64.toInt_inj.mp (by simpa using h)⟩
  simp only [bne, hzero, hmin, hneg]

theorem div_preserves (a b : Int64) :
    (if Cel.divOk a b then some (a / b).toInt else none) = div a.toInt b.toInt := by
  by_cases h : Cel.divOk a b = true
  · have defined := h
    change (b != 0 && !(a == Int64.minValue && b == -1)) = true at defined
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at defined
    have value : (a / b).toInt = a.toInt.tdiv b.toInt := by
      rcases defined.2 with ha | hb
      · exact Int64.toInt_div_of_ne_left a b ha
      · exact Int64.toInt_div_of_ne_right a b hb
    simp [div, ← division_guard a b, h, value]
  · simp [div, ← division_guard a b, h]

theorem mod_preserves (a b : Int64) :
    (if Cel.modOk a b then some (a % b).toInt else none) = mod a.toInt b.toInt := by
  have guard : Cel.modOk a b = Cel.divOk a b := rfl
  rw [guard]
  simp [mod, ← division_guard a b, Int64.toInt_mod]

end Cel.Semantics.Signed64

theorem Cel.Semantics.product_guard (a b limit : Nat) (pos : 0 < limit) :
    (a == 0 || decide (b ≤ (limit - 1) / a)) = true ↔ a * b < limit := by
  by_cases h : a = 0
  · simp [h, pos]
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, h, false_or,
      Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h), Nat.mul_comm b]
    omega

namespace Cel.Semantics.Unsigned64

theorem add_preserves (a b : UInt64) :
    (if Cel.addOk a b then some (a + b).toNat else none) = add a.toNat b.toNat := by
  change (if decide (a.toNat < 2 ^ 64 - b.toNat) then some (a + b).toNat else none) = _
  simp only [Nat.lt_sub_iff_add_lt]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · simp [add, checked, UInt64.toNat_add, Nat.mod_eq_of_lt h, h]
  · simp [add, checked, h]

theorem mul_preserves (a b : UInt64) :
    (if Cel.mulOk a b then some (a * b).toNat else none) = mul a.toNat b.toNat := by
  have guard : Cel.mulOk a b = true ↔ a.toNat * b.toNat < 2 ^ 64 :=
    product_guard _ _ _ (by decide)
  simp only [guard]
  by_cases h : a.toNat * b.toNat < 2 ^ 64
  · simp [mul, checked, UInt64.toNat_mul, Nat.mod_eq_of_lt h, h]
  · simp [mul, checked, h]

theorem sub_preserves (a b : UInt64) :
    (if Cel.subOk a b then some (a - b).toNat else none) = sub a.toNat b.toNat := by
  change (if decide (b ≤ a) then some (a - b).toNat else none) = _
  by_cases h : b ≤ a
  · have hn := UInt64.le_iff_toNat_le.mp h
    simp [sub, h, hn, UInt64.toNat_sub_of_le a b h]
  · have hn : ¬ b.toNat ≤ a.toNat := fun hn => h (UInt64.le_iff_toNat_le.mpr hn)
    simp [sub, h, hn]

theorem div_preserves (a b : UInt64) :
    (if Cel.divOk a b then some (a / b).toNat else none) = div a.toNat b.toNat := by
  change (if b != 0 then some (a / b).toNat else none) = _
  have hz : b.toNat = 0 ↔ b = 0 := by
    constructor
    · intro h
      exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h
      simp [h]
  by_cases h : b = 0 <;> simp [div, hz, h, UInt64.toNat_div]

theorem mod_preserves (a b : UInt64) :
    (if Cel.modOk a b then some (a % b).toNat else none) = mod a.toNat b.toNat := by
  change (if b != 0 then some (a % b).toNat else none) = _
  have hz : b.toNat = 0 ↔ b = 0 := by
    constructor
    · intro h
      exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h
      simp [h]
  by_cases h : b = 0 <;> simp [mod, hz, h, UInt64.toNat_mod]

end Cel.Semantics.Unsigned64

namespace Cel.Semantics

theorem array_index_preserves (xs : Array α) (i : Int64) :
    xs[i]? = index xs.toList i.toInt := by
  by_cases hn : i.toInt < 0
  · have hn' : ¬ 0 ≤ i.toInt := by omega
    rw [index, ite_eq_left hn]
    exact getElem?_neg xs i (fun h => hn' h.1)
  · have hn' : 0 ≤ i.toInt := by omega
    simp only [index, ite_eq_right hn, Array.getElem?_toList]
    by_cases hb : i.toInt.toNat < xs.size
    · rw [getElem?_pos xs i ⟨hn', hb⟩, getElem?_pos xs i.toInt.toNat hb]
      rfl
    · rw [getElem?_neg xs i (fun h => hb h.2), getElem?_neg xs i.toInt.toNat hb]

theorem list_index_preserves (xs : List α) (i : Int64) :
    xs[i]? = index xs i.toInt := by
  by_cases hn : i.toInt < 0
  · have hn' : ¬ 0 ≤ i.toInt := by omega
    rw [index, ite_eq_left hn]
    exact getElem?_neg xs i (fun h => hn' h.1)
  · have hn' : 0 ≤ i.toInt := by omega
    rw [index, ite_eq_right hn]
    by_cases hb : i.toInt.toNat < xs.length
    · rw [getElem?_pos xs i ⟨hn', hb⟩, getElem?_pos xs i.toInt.toNat hb]
      rfl
    · rw [getElem?_neg xs i (fun h => hb h.2), getElem?_neg xs i.toInt.toNat hb]

end Cel.Semantics
