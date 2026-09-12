module

public import Protovalidate.Cel.SourcePrimitives
public import Protovalidate.Cel.SourceProof
public import Protovalidate.Cel.IntegerLaws
public import Protovalidate.Cel.TimeLaws
public import Init.Data.Int.Compare
import all Init.Data.ByteArray.Basic

@[expose] public section

namespace Cel.Source.Primitives

private theorem bytes_toList_loop (bytes : ByteArray) (offset : Nat) (reversed : List UInt8) :
    ByteArray.toList.loop bytes offset reversed = reversed.reverse ++ bytes.data.toList.drop offset := by
  rw [ByteArray.toList.loop]
  split
  · rename_i bound
    rw [bytes_toList_loop bytes (offset + 1) (bytes.get! offset :: reversed),
      List.reverse_cons, List.append_assoc]
    have listBound : offset < bytes.data.toList.length := bound
    rw [List.drop_eq_getElem_cons listBound]
    simp [ByteArray.get!, bound]
    rfl
  · rename_i finished
    have listBound : bytes.data.toList.length ≤ offset := by simpa using Nat.le_of_not_lt finished
    rw [List.drop_eq_nil_of_le listBound, List.append_nil]
termination_by bytes.size - offset

theorem bytes_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList :=
  (bytes_toList_loop bytes 0 []).trans (by simp)

theorem bytes_toList_size (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [bytes_toList]
  rfl

theorem bytes_toList_injective (a b : ByteArray) : a.toList = b.toList ↔ a = b := by
  simp [bytes_toList, ByteArray.ext_iff]

theorem bytes_beq (a b : ByteArray) : (a == b) = true ↔ a = b := by
  change (a.data == b.data) = true ↔ _
  simp [ByteArray.ext_iff]

theorem bytes_beq_toList (a b : ByteArray) : (a == b) = (a.toList == b.toList) := by
  apply Bool.eq_iff_iff.mpr
  simp [bytes_beq, bytes_toList_injective]

theorem bytes_toList_extract (bytes : ByteArray) (start finish : Nat) :
    (bytes.extract start finish).toList = (bytes.toList.drop start).take (finish - start) := by
  simp [bytes_toList, Array.toList_extract]

theorem bytes_concat (native : Native) (a b : ByteArray) :
    apply native .add [reflect a, reflect b] = .ok (reflect (a + b)) := by
  simp [apply, reflect, Reflect.reflect, bytes_toList]
  rfl

theorem bytes_equal (native : Native) (a b : ByteArray) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (decide (a = b))) := by
  simp [apply, reflect, Reflect.reflect, equal, depth, equalAt, comparisonNumbers?, numericValue?,
    bind, Option.bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [bytes_toList_injective]

theorem bytes_startsWith (native : Native) (value pattern : ByteArray) :
    apply native .startsWith [reflect value, reflect pattern] =
      .ok (.boolean (value.startsWith pattern)) := by
  simp only [apply, reflect, Reflect.reflect, ByteArray.startsWith]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [bytes_toList_size, bytes_beq, ← bytes_toList_injective, bytes_toList_extract, and_comm]

theorem bytes_endsWith (native : Native) (value pattern : ByteArray) :
    apply native .endsWith [reflect value, reflect pattern] =
      .ok (.boolean (value.endsWith pattern)) := by
  simp only [apply, reflect, Reflect.reflect, ByteArray.endsWith]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [bytes_toList_size, bytes_beq, ← bytes_toList_injective, bytes_toList_extract, and_comm]
  intro bound
  rw [List.take_of_length_le (by simp [bytes_toList_size])]

theorem bytes_contains (native : Native) (value pattern : ByteArray) :
    apply native .contains [reflect value, reflect pattern] =
      .ok (.boolean (Cel.contains value pattern)) := by
  simp [apply, reflect, Reflect.reflect, contains, listContains, Cel.contains, Cel.Contains.contains,
    bytes_toList_size, bytes_beq_toList, bytes_toList_extract]

instance : Reflect Cel.Timestamp := ⟨fun value => .timestamp value.toTotalNanos⟩
instance : Reflect Cel.Duration := ⟨fun value => .duration value.toTotalNanos⟩

theorem timestampResult_represents (value : Option Cel.Timestamp) :
    RepresentsValue value (timeResult .timestamp (value.map (·.toTotalNanos))) := by
  cases value <;> intro observed <;> simp [timeResult, toExcept, reflect, Reflect.reflect]

theorem durationResult_represents (value : Option Cel.Duration) :
    RepresentsValue value (timeResult .duration (value.map (·.toTotalNanos))) := by
  cases value <;> intro observed <;> simp [timeResult, toExcept, reflect, Reflect.reflect]

theorem timestamp_add_represents (native : Native) (a : Cel.Timestamp) (b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.addOk a b then some (a + b) else none)
      (apply native .add [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .timestamp
    (Cel.Semantics.Time.timestampAddDuration a.toTotalNanos b.toTotalNanos))
  rw [← Cel.Semantics.Time.timestamp_add_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    timestampResult_represents (if Cel.addOk a b then some (a + b) else none)

theorem duration_add_timestamp_represents (native : Native) (a : Cel.Duration) (b : Cel.Timestamp)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.addOk a b then some (a + b) else none)
      (apply native .add [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .timestamp
    (Cel.Semantics.Time.timestampAddDuration b.toTotalNanos a.toTotalNanos))
  rw [← Cel.Semantics.Time.duration_add_timestamp_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    timestampResult_represents (if Cel.addOk a b then some (a + b) else none)

theorem timestamp_sub_represents (native : Native) (a : Cel.Timestamp) (b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.subOk a b then some (a - b) else none)
      (apply native .sub [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .timestamp
    (Cel.Semantics.Time.timestampSubDuration a.toTotalNanos b.toTotalNanos))
  rw [← Cel.Semantics.Time.timestamp_sub_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    timestampResult_represents (if Cel.subOk a b then some (a - b) else none)

theorem timestamp_difference_represents (native : Native) (a b : Cel.Timestamp)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.subOk a b then some (a - b) else none)
      (apply native .sub [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .duration
    (Cel.Semantics.Time.timestampDifference a.toTotalNanos b.toTotalNanos))
  rw [← Cel.Semantics.Time.timestamp_difference_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    durationResult_represents (if Cel.subOk a b then some (a - b) else none)

theorem duration_add_represents (native : Native) (a b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.addOk a b then some (a + b) else none)
      (apply native .add [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .duration
    (Cel.Semantics.Time.durationAdd a.toTotalNanos b.toTotalNanos))
  rw [← Cel.Semantics.Time.duration_add_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    durationResult_represents (if Cel.addOk a b then some (a + b) else none)

theorem duration_sub_represents (native : Native) (a b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    RepresentsValue (if Cel.subOk a b then some (a - b) else none)
      (apply native .sub [reflect a, reflect b]) := by
  change RepresentsValue _ (timeResult .duration
    (Cel.Semantics.Time.durationSub a.toTotalNanos b.toTotalNanos))
  rw [← Cel.Semantics.Time.duration_sub_preserves a b ha hb]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    durationResult_represents (if Cel.subOk a b then some (a - b) else none)

theorem duration_neg_represents (native : Native) (a : Cel.Duration) (ha : a.valid = true) :
    RepresentsValue (if Cel.negOk a then some (-a) else none)
      (apply native .neg [reflect a]) := by
  change RepresentsValue _ (timeResult .duration (Cel.Semantics.Time.durationNeg a.toTotalNanos))
  rw [← Cel.Semantics.Time.duration_neg_preserves a ha]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    durationResult_represents (if Cel.negOk a then some (-a) else none)

instance : Reflect Cel.Numeric.Value where
  reflect
    | .signed value => .signed value
    | .unsigned value => .unsigned value
    | .double bits => .double bits

theorem number_reflect (value : Cel.Numeric.Value) :
    number? (reflect value) = some (Number.ofNumeric (Cel.Numeric.number value)) := by
  cases value <;> rfl

theorem numericValue_reflect (value : Cel.Numeric.Value) :
    numericValue? (reflect value) = some value := by
  cases value <;> rfl

theorem comparisonNumbers_reflect (a b : Cel.Numeric.Value) :
    comparisonNumbers? (reflect a) (reflect b) =
      some (Number.ofNumeric (Cel.Numeric.comparisonNumbers a b).1,
        Number.ofNumeric (Cel.Numeric.comparisonNumbers a b).2) := by
  simp [comparisonNumbers?, numericValue_reflect, bind, Option.bind, pure]

@[simp] theorem comparisonNumbers_signed (a b : Int) :
    comparisonNumbers? (.signed a) (.signed b) = some (.finite a 1, .finite b 1) := rfl

@[simp] theorem comparisonNumbers_unsigned (a b : Nat) :
    comparisonNumbers? (.unsigned a) (.unsigned b) = some (.finite a 1, .finite b 1) := rfl

@[simp] theorem comparisonNumbers_double (a b : UInt64) :
    comparisonNumbers? (.double a) (.double b) = some (doubleNumber a, doubleNumber b) := rfl

@[simp] theorem comparisonNumbers_boolean (a b : Bool) :
    comparisonNumbers? (.boolean a) (.boolean b) = none := rfl

@[simp] theorem comparisonNumbers_string (a b : String) :
    comparisonNumbers? (.string a) (.string b) = none := rfl

theorem compare_ofNumeric (a b : Cel.Numeric.Number) :
    (Number.ofNumeric a).compare (Number.ofNumeric b) =
      toExcept (a.compare b) .invalidFormat := by
  cases a <;> cases b <;> rfl

theorem equal_ofNumeric (a b : Cel.Numeric.Number) :
    (Number.ofNumeric a).equal (Number.ofNumeric b) = (a.compare b).any (· == .eq) := by
  rw [Number.equal, compare_ofNumeric]
  cases a.compare b <;> rfl

theorem numeric_ordered (a b : Cel.Numeric.Value) :
    ordered (reflect a) (reflect b) = toExcept (Cel.Numeric.compare a b) .invalidFormat := by
  simp only [ordered, comparisonNumbers_reflect, compare_ofNumeric, Cel.Numeric.compare]

theorem numeric_depth (value : Cel.Numeric.Value) : depth (reflect value) = 1 := by
  cases value <;> simp [depth, reflect, Reflect.reflect]

theorem numeric_equal (native : Native) (a b : Cel.Numeric.Value) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (Cel.Numeric.equal a b)) := by
  simp only [apply, equal, numeric_depth, equalAt, comparisonNumbers_reflect, equal_ofNumeric,
    Cel.Numeric.equal, Cel.Numeric.compare, bind, Except.bind, pure, Except.pure]

theorem numeric_comparison_represents (a b : Cel.Numeric.Value) (select : Ordering → Bool) :
    RepresentsValue
      (if Cel.Numeric.orderOk a b then some ((Cel.Numeric.compare a b).any select) else none)
      (do pure (.boolean (select (← ordered (reflect a) (reflect b))))) := by
  rw [numeric_ordered]
  cases h : Cel.Numeric.compare a b <;>
    intro observed <;>
      simp [Cel.Numeric.orderOk, h, toExcept, bind, Except.bind,
        pure, Except.pure, reflect, Reflect.reflect]

theorem numeric_less_represents (native : Native) (a b : Cel.Numeric.Value) :
    RepresentsValue (if Cel.Numeric.orderOk a b then some (Cel.Numeric.less a b) else none)
      (apply native .less [reflect a, reflect b]) := by
  simpa only [apply, Cel.Numeric.less] using numeric_comparison_represents a b (· == .lt)

theorem numeric_lessEqual_represents (native : Native) (a b : Cel.Numeric.Value) :
    RepresentsValue (if Cel.Numeric.orderOk a b then some (Cel.Numeric.lessEqual a b) else none)
      (apply native .lessEqual [reflect a, reflect b]) := by
  simpa only [apply, Cel.Numeric.lessEqual] using numeric_comparison_represents a b (· != .gt)

theorem numeric_greater_represents (native : Native) (a b : Cel.Numeric.Value) :
    RepresentsValue (if Cel.Numeric.orderOk a b then some (Cel.Numeric.greater a b) else none)
      (apply native .greater [reflect a, reflect b]) := by
  simpa only [apply, Cel.Numeric.greater] using numeric_comparison_represents a b (· == .gt)

theorem numeric_greaterEqual_represents (native : Native) (a b : Cel.Numeric.Value) :
    RepresentsValue (if Cel.Numeric.orderOk a b then some (Cel.Numeric.greaterEqual a b) else none)
      (apply native .greaterEqual [reflect a, reflect b]) := by
  simpa only [apply, Cel.Numeric.greaterEqual] using numeric_comparison_represents a b (· != .lt)

@[simp] theorem reflect_numeric_int64 (value : Int64) :
    reflect (Cel.Numeric.ofInt64 value) = reflect value := rfl

@[simp] theorem reflect_numeric_uint64 (value : UInt64) :
    reflect (Cel.Numeric.ofUInt64 value) = reflect value := rfl

@[simp] theorem reflect_numeric_float (value : Float) :
    reflect (Cel.Numeric.ofFloat value) = reflect value := rfl

@[simp] theorem reflect_int32_widen (value : Int32) :
    reflect value.toInt64 = reflect value := by
  simp [reflect, Reflect.reflect]

@[simp] theorem reflect_uint32_widen (value : UInt32) :
    reflect value.toUInt64 = reflect value := rfl

@[simp] theorem reflect_float32_widen (value : Float32) :
    reflect value.toFloat = reflect value := rfl

theorem signedResult_represents (value : Option Int64) (fault : Fault) :
    RepresentsValue value (signedResult (value.map Int64.toInt) fault) := by
  cases value <;> intro observed <;> simp [signedResult, toExcept, reflect, Reflect.reflect]

theorem unsignedResult_represents (value : Option UInt64) (fault : Fault) :
    RepresentsValue value (unsignedResult (value.map UInt64.toNat) fault) := by
  cases value <;> intro observed <;> simp [unsignedResult, toExcept, reflect, Reflect.reflect]

theorem signed_add (native : Native) (a b : Int64) :
    apply native .add [reflect a, reflect b] =
      signedResult (if Cel.addOk a b then some (a + b).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.add a.toInt b.toInt) = _
  rw [Cel.Semantics.Signed64.add_preserves]

theorem signed_sub (native : Native) (a b : Int64) :
    apply native .sub [reflect a, reflect b] =
      signedResult (if Cel.subOk a b then some (a - b).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.sub a.toInt b.toInt) = _
  rw [Cel.Semantics.Signed64.sub_preserves]

theorem signed_mul (native : Native) (a b : Int64) :
    apply native .mul [reflect a, reflect b] =
      signedResult (if Cel.mulOk a b then some (a * b).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.mul a.toInt b.toInt) = _
  rw [Cel.Semantics.Signed64.mul_preserves]

theorem signed_neg (native : Native) (a : Int64) :
    apply native .neg [reflect a] =
      signedResult (if Cel.negOk a then some (-a).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.neg a.toInt) = _
  rw [Cel.Semantics.Signed64.neg_preserves]

theorem signed_div (native : Native) (a b : Int64) :
    apply native .div [reflect a, reflect b] =
      signedResult (if Cel.divOk a b then some (a / b).toInt else none)
        (if b.toInt = 0 then .divisionByZero else .overflow) := by
  change signedResult (Cel.Semantics.Signed64.div a.toInt b.toInt) _ = _
  rw [Cel.Semantics.Signed64.div_preserves]

theorem signed_mod (native : Native) (a b : Int64) :
    apply native .mod [reflect a, reflect b] =
      signedResult (if Cel.modOk a b then some (a % b).toInt else none)
        (if b.toInt = 0 then .divisionByZero else .overflow) := by
  change signedResult (Cel.Semantics.Signed64.mod a.toInt b.toInt) _ = _
  rw [Cel.Semantics.Signed64.mod_preserves]

theorem unsigned_add (native : Native) (a b : UInt64) :
    apply native .add [reflect a, reflect b] =
      unsignedResult (if Cel.addOk a b then some (a + b).toNat else none) := by
  change unsignedResult (Cel.Semantics.Unsigned64.add a.toNat b.toNat) = _
  rw [Cel.Semantics.Unsigned64.add_preserves]

theorem unsigned_sub (native : Native) (a b : UInt64) :
    apply native .sub [reflect a, reflect b] =
      unsignedResult (if Cel.subOk a b then some (a - b).toNat else none) := by
  change unsignedResult (Cel.Semantics.Unsigned64.sub a.toNat b.toNat) = _
  rw [Cel.Semantics.Unsigned64.sub_preserves]

theorem unsigned_mul (native : Native) (a b : UInt64) :
    apply native .mul [reflect a, reflect b] =
      unsignedResult (if Cel.mulOk a b then some (a * b).toNat else none) := by
  change unsignedResult (Cel.Semantics.Unsigned64.mul a.toNat b.toNat) = _
  rw [Cel.Semantics.Unsigned64.mul_preserves]

theorem unsigned_div (native : Native) (a b : UInt64) :
    apply native .div [reflect a, reflect b] =
      unsignedResult (if Cel.divOk a b then some (a / b).toNat else none) .divisionByZero := by
  change unsignedResult (Cel.Semantics.Unsigned64.div a.toNat b.toNat) _ = _
  rw [Cel.Semantics.Unsigned64.div_preserves]

theorem unsigned_mod (native : Native) (a b : UInt64) :
    apply native .mod [reflect a, reflect b] =
      unsignedResult (if Cel.modOk a b then some (a % b).toNat else none) .divisionByZero := by
  change unsignedResult (Cel.Semantics.Unsigned64.mod a.toNat b.toNat) _ = _
  rw [Cel.Semantics.Unsigned64.mod_preserves]

theorem string_size (native : Native) (value : String) :
    apply native .size [reflect value] =
      signedResult (if value.length < 9223372036854775808 then
        some (Int64.ofNat value.length).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.checked value.length) = _
  rw [Cel.Semantics.Signed64.size_preserves]

theorem list_size (native : Native) (values : List Value) :
    apply native .size [.list values] =
      signedResult (if values.length < 9223372036854775808 then
        some (Int64.ofNat values.length).toInt else none) := by
  change signedResult (Cel.Semantics.Signed64.checked values.length) = _
  rw [Cel.Semantics.Signed64.size_preserves]

theorem signed_less (native : Native) (a b : Int64) :
    apply native .less [reflect a, reflect b] = .ok (.boolean (decide (a < b))) := by
  simp [apply, reflect, Reflect.reflect, ordered, Number.compare,
    bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_lt, ← Int64.lt_iff_toInt_lt]

theorem signed_lessEqual (native : Native) (a b : Int64) :
    apply native .lessEqual [reflect a, reflect b] = .ok (.boolean (decide (a ≤ b))) := by
  simp [apply, reflect, Reflect.reflect, ordered, Number.compare,
    bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_ne_gt, ← Int64.le_iff_toInt_le]

theorem signed_greater (native : Native) (a b : Int64) :
    apply native .greater [reflect a, reflect b] = .ok (.boolean (decide (b < a))) := by
  simp [apply, reflect, Reflect.reflect, ordered, Number.compare,
    bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_gt, ← Int64.lt_iff_toInt_lt]

theorem signed_greaterEqual (native : Native) (a b : Int64) :
    apply native .greaterEqual [reflect a, reflect b] = .ok (.boolean (decide (b ≤ a))) := by
  simp [apply, reflect, Reflect.reflect, ordered, Number.compare,
    bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_ne_lt, ← Int64.le_iff_toInt_le]

theorem signed_equal (native : Native) (a b : Int64) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (decide (a = b))) := by
  simp [apply, reflect, Reflect.reflect, equal, depth, equalAt, Number.equal,
    Number.compare, bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int64.toInt_inj]

theorem boolean_equal (native : Native) (a b : Bool) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (a == b)) := by
  simp [apply, reflect, Reflect.reflect, equal, depth, equalAt,
    bind, Except.bind, pure, Except.pure]

theorem string_equal (native : Native) (a b : String) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (a == b)) := by
  simp [apply, reflect, Reflect.reflect, equal, depth, equalAt,
    bind, Except.bind, pure, Except.pure]

theorem string_contains (native : Native) (value pattern : String) :
    apply native .contains [reflect value, reflect pattern] =
      .ok (.boolean (Cel.contains value pattern)) := rfl

theorem string_startsWith (native : Native) (value pattern : String) :
    apply native .startsWith [reflect value, reflect pattern] =
      .ok (.boolean (value.startsWith pattern)) := rfl

theorem string_endsWith (native : Native) (value pattern : String) :
    apply native .endsWith [reflect value, reflect pattern] =
      .ok (.boolean (value.endsWith pattern)) := rfl

theorem string_concat (native : Native) (a b : String) :
    apply native .add [reflect a, reflect b] = .ok (reflect (a + b)) := rfl

theorem boolean_toBool (native : Native) (value : Bool) :
    apply native .toBool [reflect value] = .ok (reflect (Cel.toBool value)) := rfl

theorem string_toString (native : Native) (value : String) :
    apply native .toString [reflect value] = .ok (reflect (Cel.toString value)) := rfl

theorem boolean_toString (native : Native) (value : Bool) :
    apply native .toString [reflect value] = .ok (reflect (Cel.toString value)) := by
  cases value <;> rfl

theorem signed_toString (native : Native) (value : Int64) :
    apply native .toString [reflect value] = .ok (reflect (Cel.toString value)) := rfl

theorem unsigned_toString (native : Native) (value : UInt64) :
    apply native .toString [reflect value] = .ok (reflect (Cel.toString value)) := rfl

theorem string_toBytes (native : Native) (value : String) :
    apply native .toBytes [reflect value] = .ok (reflect value.toUTF8) := rfl

theorem signed_toInt (native : Native) (value : Int64) :
    apply native .toInt [reflect value] = .ok (reflect (Cel.toInt value)) := by
  change signedResult (Cel.Semantics.Signed64.checked value.toInt) = _
  have bounds : Cel.Semantics.Signed64.inRange value.toInt = true := by
    simp only [Cel.Semantics.Signed64.inRange, Bool.and_eq_true, decide_eq_true_eq]
    have := value.toInt_lt
    have := value.le_toInt
    omega
  simp [signedResult, Cel.Semantics.Signed64.checked, bounds, toExcept]
  rfl

theorem unsigned_toUInt (native : Native) (value : UInt64) :
    apply native .toUInt [reflect value] = .ok (reflect (Cel.toUInt value)) := by
  change unsignedResult (Cel.Semantics.Unsigned64.checked value.toNat) = _
  have bounds : value.toNat < 18446744073709551616 := value.toNat_lt
  simp [unsignedResult, Cel.Semantics.Unsigned64.checked, bounds, toExcept]
  rfl

theorem unsigned_toInt_represents (native : Native) (value : UInt64) :
    RepresentsValue (if Cel.toIntOk value then some (Cel.toInt value) else none)
      (apply native .toInt [reflect value]) := by
  change RepresentsValue (if decide (value.toNat < 2 ^ 63) then some value.toInt64 else none)
    (signedResult (Cel.Semantics.Signed64.checked value.toNat))
  by_cases bound : value.toNat < 2 ^ 63
  · have converted : value.toInt64.toInt = value.toNat := by
      change value.toBitVec.toInt = value.toNat
      exact BitVec.toInt_eq_toNat_of_lt (by change 2 * value.toNat < 2 ^ 64; omega)
    have valid : Cel.Semantics.Signed64.inRange value.toNat = true := by
      simp only [Cel.Semantics.Signed64.inRange, Bool.and_eq_true, decide_eq_true_eq]
      omega
    intro observed
    simp [bound, signedResult, Cel.Semantics.Signed64.checked, valid, toExcept,
      reflect, Reflect.reflect, converted]
  · have invalid : Cel.Semantics.Signed64.inRange value.toNat = false := by
      simp only [Cel.Semantics.Signed64.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    intro observed
    simp [bound, signedResult, Cel.Semantics.Signed64.checked, invalid, toExcept]

theorem signed_toUInt_represents (native : Native) (value : Int64) :
    RepresentsValue (if Cel.toUIntOk value then some (Cel.toUInt value) else none)
      (apply native .toUInt [reflect value]) := by
  change RepresentsValue (if decide (0 ≤ value) then some value.toUInt64 else none)
    (if 0 ≤ value.toInt then unsignedResult (Cel.Semantics.Unsigned64.checked value.toInt.toNat)
      else .error .overflow)
  by_cases bound : 0 ≤ value.toInt
  · have nativeBound : (0 : Int64) ≤ value := Int64.le_iff_toInt_le.mpr (by simpa using bound)
    have converted : value.toUInt64.toNat = value.toInt.toNat := by
      rw [Int64.toNat_toUInt64_of_le nativeBound]
      rfl
    have valid : value.toInt.toNat < 18446744073709551616 := by
      have := value.toInt_lt
      omega
    intro observed
    simp only [bound, nativeBound, decide_true, ite_true, unsignedResult,
      Cel.Semantics.Unsigned64.checked, valid, Option.map_some, toExcept,
      Except.ok.injEq, Option.some.injEq, exists_eq_left',
      reflect, Reflect.reflect, converted]
  · have nativeBound : ¬ (0 : Int64) ≤ value := fun h =>
      bound (by simpa using Int64.le_iff_toInt_le.mp h)
    intro observed
    simp [bound, nativeBound]

theorem string_toBool_represents (native : Native) (value : String) :
    RepresentsValue (if Cel.toBoolOk value then some (Cel.toBool value) else none)
      (apply native .toBool [reflect value]) := by
  intro observed
  change (boolConversion (.string value) = .ok observed) ↔ _
  simp only [boolConversion, List.mem_cons, List.not_mem_nil, or_false]
  by_cases yes : value = "1" ∨ value = "t" ∨ value = "T" ∨ value = "true" ∨
      value = "TRUE" ∨ value = "True"
  · have yesBool : Cel.toBool value = true := by
      simpa only [Cel.toBool, Cel.ToBool.toBool, Bool.or_eq_true, beq_iff_eq, or_assoc] using yes
    have valid : Cel.toBoolOk value = true := by
      change (Cel.toBool value || _ || _ || _ || _ || _ || _) = true
      simp [yesBool]
    simp [yes, valid, yesBool, reflect, Reflect.reflect]
  · have noBool : Cel.toBool value = false := by
      apply Bool.eq_false_iff.mpr
      intro positive
      apply yes
      simpa only [Cel.toBool, Cel.ToBool.toBool, Bool.or_eq_true, beq_iff_eq, or_assoc] using positive
    by_cases no : value = "0" ∨ value = "f" ∨ value = "F" ∨ value = "false" ∨
        value = "FALSE" ∨ value = "False"
    · have valid : Cel.toBoolOk value = true := by
        change (Cel.toBool value || _ || _ || _ || _ || _ || _) = true
        simpa only [noBool, Bool.false_or, Bool.or_eq_true, beq_iff_eq, or_assoc] using no
      simp [yes, no, valid, noBool, reflect, Reflect.reflect]
    · have invalid : Cel.toBoolOk value = false := by
        apply Bool.eq_false_iff.mpr
        change ¬ (Cel.toBool value || _ || _ || _ || _ || _ || _) = true
        simpa only [noBool, Bool.false_or, Bool.or_eq_true, beq_iff_eq, or_assoc] using no
      simp [yes, no, invalid]

theorem string_toInt_represents (native : Native) (value : String) :
    RepresentsValue (if Cel.toIntOk value then some (Cel.toInt value) else none)
      (apply native .toInt [reflect value]) := by
  have parser : parseInt value = Cel.parseIntString? value := rfl
  cases parsed : Cel.parseIntString? value with
  | none =>
      intro observed
      simp [apply, reflect, Reflect.reflect, intConversion, parser, parsed,
        Cel.toIntOk, Cel.IntConversionOk.valid]
  | some integer =>
      have guard : (-2 ^ 63 ≤ integer && integer < 2 ^ 63) =
          Cel.Semantics.Signed64.inRange integer := by
        apply Bool.eq_iff_iff.mpr
        simp only [Cel.Semantics.Signed64.inRange, Bool.and_eq_true, decide_eq_true_eq]
        omega
      have nativeGuard : Cel.toIntOk value = Cel.Semantics.Signed64.inRange integer := by
        change (Cel.parseIntString? value).any _ = _
        rw [parsed]
        exact guard
      have nativeValue : Cel.toInt value = Int64.ofInt integer := by
        change ((Cel.parseIntString? value).map Int64.ofInt).getD 0 = _
        simp [parsed]
      by_cases valid : Cel.Semantics.Signed64.inRange integer = true
      · have bounds := valid
        simp only [Cel.Semantics.Signed64.inRange, Bool.and_eq_true, decide_eq_true_eq] at bounds
        have converted : (Int64.ofInt integer).toInt = integer :=
          Int64.toInt_ofInt_of_le bounds.1 (by omega)
        intro observed
        simp [apply, reflect, Reflect.reflect, intConversion, parser, parsed,
          nativeGuard, nativeValue, signedResult, Cel.Semantics.Signed64.checked,
          valid, toExcept, converted]
      · intro observed
        simp [apply, reflect, Reflect.reflect, intConversion, parser, parsed,
          nativeGuard, signedResult, Cel.Semantics.Signed64.checked, valid, toExcept]

theorem string_toUInt_represents (native : Native) (value : String) :
    RepresentsValue (if Cel.toUIntOk value then some (Cel.toUInt value) else none)
      (apply native .toUInt [reflect value]) := by
  cases parsed : value.toNat? with
  | none =>
      intro observed
      simp [apply, reflect, Reflect.reflect, uintConversion, parsed,
        Cel.toUIntOk, Cel.UIntConversionOk.valid]
  | some integer =>
      by_cases valid : integer < 2 ^ 64
      · have converted : (UInt64.ofNat integer).toNat = integer := by
          simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt valid]
        intro observed
        simp [apply, reflect, Reflect.reflect, uintConversion, parsed,
          Cel.toUIntOk, Cel.UIntConversionOk.valid, Cel.toUInt, Cel.ToUInt.toUInt,
          unsignedResult, Cel.Semantics.Unsigned64.checked, valid, toExcept, converted]
      · intro observed
        simp [apply, reflect, Reflect.reflect, uintConversion, parsed,
          Cel.toUIntOk, Cel.UIntConversionOk.valid, unsignedResult,
          Cel.Semantics.Unsigned64.checked, valid, toExcept]

theorem bytes_toString_represents (native : Native) (value : ByteArray) :
    RepresentsValue (if Cel.toStringOk value then some (Cel.toString value) else none)
      (apply native .toString [reflect value]) := by
  have rebuilt : (ByteArray.mk value.toList.toArray) = value := by
    simp [bytes_toList]
  change RepresentsValue (if (String.fromUTF8? value).isSome then
      some ((String.fromUTF8? value).getD "") else none)
    (toExcept ((String.fromUTF8? (ByteArray.mk value.toList.toArray)).map Value.string) .invalidFormat)
  rw [rebuilt]
  cases h : String.fromUTF8? value <;> intro observed <;>
    simp [h, toExcept, reflect, Reflect.reflect]

theorem string_size_represents (native : Native) (value : String) :
    RepresentsValue (if value.length < 9223372036854775808 then
        some (Int64.ofNat value.length) else none)
      (apply native .size [reflect value]) := by
  rw [string_size]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if value.length < 9223372036854775808 then
      some (Int64.ofNat value.length) else none) .overflow

theorem array_size_represents (native : Native) [Reflect α] (values : Array α) :
    RepresentsValue (if values.size < 9223372036854775808 then
        some (Int64.ofNat values.size) else none)
      (apply native .size [reflect values]) := by
  change RepresentsValue _ (apply native .size [.list (values.toList.map reflect)])
  rw [list_size]
  simpa only [List.length_map, Array.length_toList, apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if values.size < 9223372036854775808 then
      some (Int64.ofNat values.size) else none) .overflow

theorem signed_add_represents (native : Native) (a b : Int64) :
    RepresentsValue (if Cel.addOk a b then some (a + b) else none)
      (apply native .add [reflect a, reflect b]) := by
  rw [signed_add]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.addOk a b then some (a + b) else none) .overflow

theorem signed_sub_represents (native : Native) (a b : Int64) :
    RepresentsValue (if Cel.subOk a b then some (a - b) else none)
      (apply native .sub [reflect a, reflect b]) := by
  rw [signed_sub]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.subOk a b then some (a - b) else none) .overflow

theorem signed_mul_represents (native : Native) (a b : Int64) :
    RepresentsValue (if Cel.mulOk a b then some (a * b) else none)
      (apply native .mul [reflect a, reflect b]) := by
  rw [signed_mul]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.mulOk a b then some (a * b) else none) .overflow

theorem signed_neg_represents (native : Native) (a : Int64) :
    RepresentsValue (if Cel.negOk a then some (-a) else none)
      (apply native .neg [reflect a]) := by
  rw [signed_neg]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.negOk a then some (-a) else none) .overflow

theorem signed_div_represents (native : Native) (a b : Int64) :
    RepresentsValue (if Cel.divOk a b then some (a / b) else none)
      (apply native .div [reflect a, reflect b]) := by
  rw [signed_div]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.divOk a b then some (a / b) else none)
      (if b.toInt = 0 then .divisionByZero else .overflow)

theorem signed_mod_represents (native : Native) (a b : Int64) :
    RepresentsValue (if Cel.modOk a b then some (a % b) else none)
      (apply native .mod [reflect a, reflect b]) := by
  rw [signed_mod]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    signedResult_represents (if Cel.modOk a b then some (a % b) else none)
      (if b.toInt = 0 then .divisionByZero else .overflow)

theorem unsigned_add_represents (native : Native) (a b : UInt64) :
    RepresentsValue (if Cel.addOk a b then some (a + b) else none)
      (apply native .add [reflect a, reflect b]) := by
  rw [unsigned_add]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    unsignedResult_represents (if Cel.addOk a b then some (a + b) else none) .overflow

theorem unsigned_sub_represents (native : Native) (a b : UInt64) :
    RepresentsValue (if Cel.subOk a b then some (a - b) else none)
      (apply native .sub [reflect a, reflect b]) := by
  rw [unsigned_sub]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    unsignedResult_represents (if Cel.subOk a b then some (a - b) else none) .overflow

theorem unsigned_mul_represents (native : Native) (a b : UInt64) :
    RepresentsValue (if Cel.mulOk a b then some (a * b) else none)
      (apply native .mul [reflect a, reflect b]) := by
  rw [unsigned_mul]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    unsignedResult_represents (if Cel.mulOk a b then some (a * b) else none) .overflow

theorem unsigned_div_represents (native : Native) (a b : UInt64) :
    RepresentsValue (if Cel.divOk a b then some (a / b) else none)
      (apply native .div [reflect a, reflect b]) := by
  rw [unsigned_div]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    unsignedResult_represents (if Cel.divOk a b then some (a / b) else none) .divisionByZero

theorem unsigned_mod_represents (native : Native) (a b : UInt64) :
    RepresentsValue (if Cel.modOk a b then some (a % b) else none)
      (apply native .mod [reflect a, reflect b]) := by
  rw [unsigned_mod]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    unsignedResult_represents (if Cel.modOk a b then some (a % b) else none) .divisionByZero

/-- The native IEEE boundary names only scalar intrinsics. Exact bit decoding,
CEL overload dispatch and error propagation are not parameters of this law.
There is no assumption about a source expression or generated predicate. -/
structure IEEE (native : Native) : Prop where
  add : ∀ a b : Float, native.doubleAdd a.toBits b.toBits = (a + b).toBits
  sub : ∀ a b : Float, native.doubleSub a.toBits b.toBits = (a - b).toBits
  mul : ∀ a b : Float, native.doubleMul a.toBits b.toBits = (a * b).toBits
  div : ∀ a b : Float, native.doubleDiv a.toBits b.toBits = (a / b).toBits
  neg : ∀ a : Float, (a.toBits ^^^ 9223372036854775808) = (-a).toBits
  equal : ∀ a b : Float, (doubleNumber a.toBits).equal (doubleNumber b.toBits) = Cel.floatEq a b
  order : ∀ a b : Float,
    (doubleNumber a.toBits).compare (doubleNumber b.toBits) =
      if Cel.floatOrderOk a b then
        .ok (if a < b then .lt else if b < a then .gt else .eq)
      else .error .invalidFormat
  toInt : ∀ a : Float, intConversion (.double a.toBits) =
    signedResult (if Cel.toIntOk a then some (Cel.toInt a).toInt else none)
  toUInt : ∀ a : Float, uintConversion (.double a.toBits) =
    unsignedResult (if Cel.toUIntOk a then some (Cel.toUInt a).toNat else none)
  fromInt : ∀ a : Int64, native.doubleFromInt a.toInt = (Cel.toDouble a).toBits
  fromNat : ∀ a : UInt64, native.doubleFromNat a.toNat = (Cel.toDouble a).toBits

theorem double_add (native : Native) (ieee : IEEE native) (a b : Float) :
    apply native .add [reflect a, reflect b] = .ok (reflect (a + b)) := by
  change Except.ok (Value.double (native.doubleAdd a.toBits b.toBits)) = _
  rw [ieee.add]
  rfl

theorem double_equal (native : Native) (ieee : IEEE native) (a b : Float) :
    apply native .equal [reflect a, reflect b] = .ok (.boolean (Cel.floatEq a b)) := by
  simp [apply, reflect, Reflect.reflect, equal, depth, equalAt,
    bind, Except.bind, pure, Except.pure, ieee.equal]

theorem double_order_error (native : Native) (ieee : IEEE native) (a b : Float)
    (undefined : Cel.floatOrderOk a b = false) :
    apply native .less [reflect a, reflect b] = .error .invalidFormat := by
  simp [apply, reflect, Reflect.reflect, ordered, ieee.order, undefined,
    bind, Except.bind]

end Cel.Source.Primitives
