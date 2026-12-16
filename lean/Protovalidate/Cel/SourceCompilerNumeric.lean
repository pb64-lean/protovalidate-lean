module

public import Protovalidate.Cel.SourceCompilerLaws

@[expose] public section

namespace Cel.Source.Compiler

class NumericView (α : Type) [Reflect α] where
  value : α → Cel.Numeric.Value
  preserves : ∀ input, reflect (value input) = reflect input

instance : NumericView Int64 := ⟨Cel.Numeric.ofInt64, fun _ => rfl⟩
instance : NumericView UInt64 := ⟨Cel.Numeric.ofUInt64, fun _ => rfl⟩
instance : NumericView Float := ⟨Cel.Numeric.ofFloat, fun _ => rfl⟩

class MixedNumeric (α β : Type) : Prop where

instance : MixedNumeric Int64 UInt64 := {}
instance : MixedNumeric UInt64 Int64 := {}
instance : MixedNumeric Int64 Float := {}
instance : MixedNumeric Float Int64 := {}
instance : MixedNumeric UInt64 Float := {}
instance : MixedNumeric Float UInt64 := {}

theorem numeric_equal [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) (a : α) (b : β) :
    Primitives.apply native .equal [reflect a, reflect b] =
      .ok (reflect (Cel.Numeric.equal (NumericView.value a) (NumericView.value b))) := by
  have same := Primitives.numeric_equal native (NumericView.value a) (NumericView.value b)
  rw [NumericView.preserves a, NumericView.preserves b] at same
  exact same

instance (priority := low) (native : Primitives.Native)
    [Reflect α] [Reflect β] [NumericView α] [NumericView β] [MixedNumeric α β] :
    Binary native .equal α β Bool where
  run a b := some (Cel.Numeric.equal (NumericView.value a) (NumericView.value b))
  correct a b := by rw [numeric_equal]; exact RepresentsValue.some _

theorem numeric_less_represents [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) (a : α) (b : β) :
    RepresentsValue
      (if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
        some (Cel.Numeric.less (NumericView.value a) (NumericView.value b)) else none)
      (Primitives.apply native .less [reflect a, reflect b]) := by
  simpa only [NumericView.preserves] using
    Primitives.numeric_less_represents native (NumericView.value a) (NumericView.value b)

instance (priority := low) (native : Primitives.Native)
    [Reflect α] [Reflect β] [NumericView α] [NumericView β] [MixedNumeric α β] :
    Binary native .less α β Bool where
  run a b := if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
    some (Cel.Numeric.less (NumericView.value a) (NumericView.value b)) else none
  correct := numeric_less_represents native

theorem numeric_lessEqual_represents [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) (a : α) (b : β) :
    RepresentsValue
      (if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
        some (Cel.Numeric.lessEqual (NumericView.value a) (NumericView.value b)) else none)
      (Primitives.apply native .lessEqual [reflect a, reflect b]) := by
  simpa only [NumericView.preserves] using
    Primitives.numeric_lessEqual_represents native (NumericView.value a) (NumericView.value b)

instance (priority := low) (native : Primitives.Native)
    [Reflect α] [Reflect β] [NumericView α] [NumericView β] [MixedNumeric α β] :
    Binary native .lessEqual α β Bool where
  run a b := if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
    some (Cel.Numeric.lessEqual (NumericView.value a) (NumericView.value b)) else none
  correct := numeric_lessEqual_represents native

theorem numeric_greater_represents [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) (a : α) (b : β) :
    RepresentsValue
      (if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
        some (Cel.Numeric.greater (NumericView.value a) (NumericView.value b)) else none)
      (Primitives.apply native .greater [reflect a, reflect b]) := by
  simpa only [NumericView.preserves] using
    Primitives.numeric_greater_represents native (NumericView.value a) (NumericView.value b)

instance (priority := low) (native : Primitives.Native)
    [Reflect α] [Reflect β] [NumericView α] [NumericView β] [MixedNumeric α β] :
    Binary native .greater α β Bool where
  run a b := if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
    some (Cel.Numeric.greater (NumericView.value a) (NumericView.value b)) else none
  correct := numeric_greater_represents native

theorem numeric_greaterEqual_represents [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) (a : α) (b : β) :
    RepresentsValue
      (if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
        some (Cel.Numeric.greaterEqual (NumericView.value a) (NumericView.value b)) else none)
      (Primitives.apply native .greaterEqual [reflect a, reflect b]) := by
  simpa only [NumericView.preserves] using
    Primitives.numeric_greaterEqual_represents native (NumericView.value a) (NumericView.value b)

instance (priority := low) (native : Primitives.Native)
    [Reflect α] [Reflect β] [NumericView α] [NumericView β] [MixedNumeric α β] :
    Binary native .greaterEqual α β Bool where
  run a b := if Cel.Numeric.orderOk (NumericView.value a) (NumericView.value b) then
    some (Cel.Numeric.greaterEqual (NumericView.value a) (NumericView.value b)) else none
  correct := numeric_greaterEqual_represents native

/-- Scalar IEEE intrinsics and bit reflection used by native floating-point expressions. -/
class Floating (native : Primitives.Native) : Prop where
  ieee : Primitives.IEEE native
  asymmetric : ∀ a b : Float, a < b → ¬ b < a
  le_iff : ∀ a b : Float, Cel.floatOrderOk a b = true → (a ≤ b ↔ ¬ b < a)
  unordered : ∀ a b : Float, Cel.floatOrderOk a b = false → ¬ a < b ∧ ¬ a ≤ b
  bits : ∀ bits : UInt64, (Float.ofBits bits).toBits = canonicalDouble bits

theorem float_literal_reflect (native : Primitives.Native) [Floating native] (bits : UInt64) :
    reflect (Float.ofBits bits) = Literal.value (.double bits) := by
  change Value.double (Float.ofBits bits).toBits = Value.double (canonicalDouble bits)
  rw [Floating.bits (native := native)]

def floatLiteral (native : Primitives.Native) [Floating native]
    (environment : Environment) (fuel : Nat) (bits : UInt64) :
    ValueCertificate native environment (fuel + 1) (.literal (.double bits)) Float :=
  .literal native environment fuel (.double bits) (Float.ofBits bits)
    (float_literal_reflect native bits)

instance (native : Primitives.Native) [Floating native] :
    Binary native .equal Float Float Bool where
  run a b := some (Cel.floatEq a b)
  correct a b := by
    rw [Primitives.double_equal native (Floating.ieee (native := native))]
    exact RepresentsValue.some _

theorem float_add (native : Primitives.Native) [Floating native] (a b : Float) :
    Primitives.apply native .add [reflect a, reflect b] = .ok (reflect (a + b)) := by
  change Except.ok (Value.double (native.doubleAdd a.toBits b.toBits)) = _
  rw [(Floating.ieee (native := native)).add]
  rfl

instance (native : Primitives.Native) [Floating native] :
    Binary native .add Float Float Float where
  run a b := some (a + b)
  correct a b := by rw [float_add]; exact RepresentsValue.some _

theorem float_sub (native : Primitives.Native) [Floating native] (a b : Float) :
    Primitives.apply native .sub [reflect a, reflect b] = .ok (reflect (a - b)) := by
  change Except.ok (Value.double (native.doubleSub a.toBits b.toBits)) = _
  rw [(Floating.ieee (native := native)).sub]
  rfl

instance (native : Primitives.Native) [Floating native] :
    Binary native .sub Float Float Float where
  run a b := some (a - b)
  correct a b := by rw [float_sub]; exact RepresentsValue.some _

theorem float_mul (native : Primitives.Native) [Floating native] (a b : Float) :
    Primitives.apply native .mul [reflect a, reflect b] = .ok (reflect (a * b)) := by
  change Except.ok (Value.double (native.doubleMul a.toBits b.toBits)) = _
  rw [(Floating.ieee (native := native)).mul]
  rfl

instance (native : Primitives.Native) [Floating native] :
    Binary native .mul Float Float Float where
  run a b := some (a * b)
  correct a b := by rw [float_mul]; exact RepresentsValue.some _

theorem float_div (native : Primitives.Native) [Floating native] (a b : Float) :
    Primitives.apply native .div [reflect a, reflect b] = .ok (reflect (a / b)) := by
  change Except.ok (Value.double (native.doubleDiv a.toBits b.toBits)) = _
  rw [(Floating.ieee (native := native)).div]
  rfl

instance (native : Primitives.Native) [Floating native] :
    Binary native .div Float Float Float where
  run a b := some (a / b)
  correct a b := by rw [float_div]; exact RepresentsValue.some _

theorem float_neg (native : Primitives.Native) [Floating native] (a : Float) :
    Primitives.apply native .neg [reflect a] = .ok (reflect (-a)) := by
  change Except.ok (Value.double (negateDouble a.toBits)) = _
  rw [(Floating.ieee (native := native)).neg]
  rfl

instance (native : Primitives.Native) [Floating native] : Unary native .neg Float Float where
  run a := some (-a)
  correct a := by rw [float_neg]; exact RepresentsValue.some _

theorem float_ordered (native : Primitives.Native) [Floating native] (a b : Float) :
    Primitives.ordered (reflect a) (reflect b) =
      if Cel.floatOrderOk a b then
        .ok (if a < b then .lt else if b < a then .gt else .eq)
      else .error .invalidFormat :=
  (Floating.ieee (native := native)).order a b

theorem float_order_guard_symm (a b : Float) :
    Cel.floatOrderOk a b = Cel.floatOrderOk b a := by
  simp [Cel.floatOrderOk, Bool.and_comm]

theorem float_less_represents (native : Primitives.Native) [Floating native] (a b : Float) :
    RepresentsValue (if Cel.floatOrderOk a b then some (decide (a < b)) else none)
      (Primitives.apply native .less [reflect a, reflect b]) := by
  simp only [Primitives.apply, float_ordered native]
  by_cases defined : Cel.floatOrderOk a b = true
  · have reverseDefined : Cel.floatOrderOk b a = true := by
      rw [← float_order_guard_symm]; exact defined
    have forwardLE := Floating.le_iff (native := native) a b defined
    have reverseLE := Floating.le_iff (native := native) b a reverseDefined
    by_cases forward : a < b
    · have reverse := Floating.asymmetric (native := native) a b forward
      intro observed
      simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
        pure, Except.pure, reflect, Reflect.reflect]
    · by_cases reverse : b < a <;> intro observed <;>
        simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
          pure, Except.pure, reflect, Reflect.reflect]
  · intro observed
    simp [defined, bind, Except.bind]

instance (native : Primitives.Native) [Floating native] :
    Binary native .less Float Float Bool where
  run a b := if Cel.floatOrderOk a b then some (decide (a < b)) else none
  correct := float_less_represents native

theorem float_lessEqual_represents (native : Primitives.Native) [Floating native] (a b : Float) :
    RepresentsValue (if Cel.floatOrderOk a b then some (decide (a ≤ b)) else none)
      (Primitives.apply native .lessEqual [reflect a, reflect b]) := by
  simp only [Primitives.apply, float_ordered native]
  by_cases defined : Cel.floatOrderOk a b = true
  · have reverseDefined : Cel.floatOrderOk b a = true := by
      rw [← float_order_guard_symm]; exact defined
    have forwardLE := Floating.le_iff (native := native) a b defined
    have reverseLE := Floating.le_iff (native := native) b a reverseDefined
    by_cases forward : a < b
    · have reverse := Floating.asymmetric (native := native) a b forward
      intro observed
      simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
        pure, Except.pure, reflect, Reflect.reflect]
    · by_cases reverse : b < a <;> intro observed <;>
        simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
          pure, Except.pure, reflect, Reflect.reflect]
  · intro observed
    simp [defined, bind, Except.bind]

instance (native : Primitives.Native) [Floating native] :
    Binary native .lessEqual Float Float Bool where
  run a b := if Cel.floatOrderOk a b then some (decide (a ≤ b)) else none
  correct := float_lessEqual_represents native

theorem float_greater_represents (native : Primitives.Native) [Floating native] (a b : Float) :
    RepresentsValue (if Cel.floatOrderOk a b then some (decide (a > b)) else none)
      (Primitives.apply native .greater [reflect a, reflect b]) := by
  simp only [Primitives.apply, float_ordered native]
  by_cases defined : Cel.floatOrderOk a b = true
  · have reverseDefined : Cel.floatOrderOk b a = true := by
      rw [← float_order_guard_symm]; exact defined
    have forwardLE := Floating.le_iff (native := native) a b defined
    have reverseLE := Floating.le_iff (native := native) b a reverseDefined
    by_cases forward : a < b
    · have reverse := Floating.asymmetric (native := native) a b forward
      intro observed
      simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
        pure, Except.pure, reflect, Reflect.reflect]
    · by_cases reverse : b < a <;> intro observed <;>
        simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
          pure, Except.pure, reflect, Reflect.reflect]
  · intro observed
    simp [defined, bind, Except.bind]

instance (native : Primitives.Native) [Floating native] :
    Binary native .greater Float Float Bool where
  run a b := if Cel.floatOrderOk a b then some (decide (a > b)) else none
  correct := float_greater_represents native

theorem float_greaterEqual_represents (native : Primitives.Native) [Floating native] (a b : Float) :
    RepresentsValue (if Cel.floatOrderOk a b then some (decide (a ≥ b)) else none)
      (Primitives.apply native .greaterEqual [reflect a, reflect b]) := by
  simp only [Primitives.apply, float_ordered native]
  by_cases defined : Cel.floatOrderOk a b = true
  · have reverseDefined : Cel.floatOrderOk b a = true := by
      rw [← float_order_guard_symm]; exact defined
    have forwardLE := Floating.le_iff (native := native) a b defined
    have reverseLE := Floating.le_iff (native := native) b a reverseDefined
    by_cases forward : a < b
    · have reverse := Floating.asymmetric (native := native) a b forward
      intro observed
      simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
        pure, Except.pure, reflect, Reflect.reflect]
    · by_cases reverse : b < a <;> intro observed <;>
        simp [defined, forward, reverse, forwardLE, reverseLE, bne, bind, Except.bind,
          pure, Except.pure, reflect, Reflect.reflect]
  · intro observed
    simp [defined, bind, Except.bind]

instance (native : Primitives.Native) [Floating native] :
    Binary native .greaterEqual Float Float Bool where
  run a b := if Cel.floatOrderOk a b then some (decide (a ≥ b)) else none
  correct := float_greaterEqual_represents native

theorem float_toInt_represents (native : Primitives.Native) [Floating native] (value : Float) :
    RepresentsValue (if Cel.toIntOk value then some (Cel.toInt value) else none)
      (Primitives.apply native .toInt [reflect value]) := by
  change RepresentsValue _ (Primitives.intConversion (.double value.toBits))
  rw [(Floating.ieee (native := native)).toInt]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    Primitives.signedResult_represents
      (if Cel.toIntOk value then some (Cel.toInt value) else none) .overflow

instance (native : Primitives.Native) [Floating native] : Unary native .toInt Float Int64 where
  run value := if Cel.toIntOk value then some (Cel.toInt value) else none
  correct := float_toInt_represents native

theorem float_toUInt_represents (native : Primitives.Native) [Floating native] (value : Float) :
    RepresentsValue (if Cel.toUIntOk value then some (Cel.toUInt value) else none)
      (Primitives.apply native .toUInt [reflect value]) := by
  change RepresentsValue _ (Primitives.uintConversion (.double value.toBits))
  rw [(Floating.ieee (native := native)).toUInt]
  simpa only [apply_ite, Option.map_some, Option.map_none] using
    Primitives.unsignedResult_represents
      (if Cel.toUIntOk value then some (Cel.toUInt value) else none) .overflow

instance (native : Primitives.Native) [Floating native] : Unary native .toUInt Float UInt64 where
  run value := if Cel.toUIntOk value then some (Cel.toUInt value) else none
  correct := float_toUInt_represents native

theorem signed_toDouble (native : Primitives.Native) [Floating native] (value : Int64) :
    Primitives.apply native .toDouble [reflect value] = .ok (reflect (Cel.toDouble value)) := by
  change Except.ok (Value.double (native.doubleFromInt value.toInt)) = _
  rw [(Floating.ieee (native := native)).fromInt]
  rfl

instance (native : Primitives.Native) [Floating native] : Unary native .toDouble Int64 Float where
  run value := some (Cel.toDouble value)
  correct value := by rw [signed_toDouble]; exact RepresentsValue.some _

theorem unsigned_toDouble (native : Primitives.Native) [Floating native] (value : UInt64) :
    Primitives.apply native .toDouble [reflect value] = .ok (reflect (Cel.toDouble value)) := by
  change Except.ok (Value.double (native.doubleFromNat value.toNat)) = _
  rw [(Floating.ieee (native := native)).fromNat]
  rfl

instance (native : Primitives.Native) [Floating native] : Unary native .toDouble UInt64 Float where
  run value := some (Cel.toDouble value)
  correct value := by rw [unsigned_toDouble]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toDouble Float Float where
  run value := some (Cel.toDouble value)
  correct value := RepresentsValue.some value

class FloatingParsing (native : Primitives.Native) : Prop where
  parse : ∀ text, native.doubleParse text = Cel.Decimal.parseBits? text

theorem string_toDouble_represents (native : Primitives.Native) [Floating native]
    [FloatingParsing native] (text : String) :
    RepresentsValue (if Cel.toDoubleOk text then some (Cel.toDouble text) else none)
      (Primitives.apply native .toDouble [reflect text]) := by
  change RepresentsValue _ (toExcept ((native.doubleParse text).map (Value.double ∘ canonicalDouble)) .invalidFormat)
  rw [FloatingParsing.parse (native := native)]
  cases parsed : Cel.Decimal.parseBits? text with
  | none =>
    simp only [Cel.toDoubleOk, DoubleConversionOk.valid, parsed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact RepresentsValue.error _
  | some bits =>
    simp only [Cel.toDoubleOk, DoubleConversionOk.valid, Cel.toDouble, ToDouble.toDouble, parsed,
      Option.isSome_some, ↓reduceIte, Option.getD_some, Option.map_some, Function.comp_apply, toExcept]
    simpa only [reflect, Reflect.reflect, Floating.bits (native := native)] using
      RepresentsValue.some (Float.ofBits bits)

instance (native : Primitives.Native) [Floating native] [FloatingParsing native] :
    Unary native .toDouble String Float where
  run text := if Cel.toDoubleOk text then some (Cel.toDouble text) else none
  correct := string_toDouble_represents native

/-- Check a generator-folded double conversion against the original string
literal. Invalid input still propagates an error through Boolean composition. -/
def parsedDoubleLiteral (native : Primitives.Native) [Floating native] [FloatingParsing native]
    (environment : Environment) (fuel : Nat) (text : String) (result : Option UInt64)
    (parsed : Cel.Decimal.parseBits? text = result) :
    ValueCertificate native environment (fuel + 2)
      (.call "double" none [.literal (.string text)]) Float where
  value := result.map Float.ofBits
  correct := by
    simp only [eval, primitive?, Literal.value, List.mapM_cons, List.mapM_nil,
      bind, Except.bind, pure, Except.pure, Primitives.apply,
      FloatingParsing.parse (native := native), parsed]
    cases result with
    | none => exact RepresentsValue.error _
    | some bits =>
      simpa only [Option.map_some, Function.comp_apply, toExcept, reflect, Reflect.reflect, Floating.bits (native := native)]
        using RepresentsValue.some (Float.ofBits bits)

class FloatingText (native : Primitives.Native) : Prop where
  format : ∀ value : Float, native.doubleFormat value.toBits = Cel.toString value

theorem float_toString (native : Primitives.Native) [FloatingText native] (value : Float) :
    Primitives.apply native .toString [reflect value] = .ok (reflect (Cel.toString value)) := by
  change Except.ok (Value.string (native.doubleFormat value.toBits)) = _
  rw [FloatingText.format (native := native)]
  rfl

instance (native : Primitives.Native) [FloatingText native] : Unary native .toString Float String where
  run value := some (Cel.toString value)
  correct value := by rw [float_toString]; exact RepresentsValue.some _

class FloatingClassification : Prop where
  nan : ∀ value : Float, (Primitives.doubleNumber value.toBits == .nan) = value.isNaN
  infinite : ∀ value : Float,
    (Primitives.doubleNumber value.toBits == .positiveInfinity ||
      Primitives.doubleNumber value.toBits == .negativeInfinity) = value.isInf
  positive : ∀ value : Float,
    (Primitives.doubleNumber value.toBits == .positiveInfinity) =
      (value.isInf && decide (value > 0))
  negative : ∀ value : Float,
    (Primitives.doubleNumber value.toBits == .negativeInfinity) =
      (value.isInf && decide (value < 0))

theorem float_isNan (native : Primitives.Native) [FloatingClassification] (value : Float) :
    Primitives.apply native .isNan [reflect value] = .ok (reflect value.isNaN) := by
  change Except.ok (Value.boolean (Primitives.doubleNumber value.toBits == .nan)) = _
  rw [FloatingClassification.nan]
  rfl

instance (native : Primitives.Native) [FloatingClassification] : Unary native .isNan Float Bool where
  run value := some value.isNaN
  correct value := by rw [float_isNan]; exact RepresentsValue.some _

theorem float_isInf (native : Primitives.Native) [FloatingClassification] (value : Float) :
    Primitives.apply native .isInf [reflect value] = .ok (reflect value.isInf) := by
  change Except.ok (Value.boolean _) = _
  rw [FloatingClassification.infinite]
  rfl

instance (native : Primitives.Native) [FloatingClassification] : Unary native .isInf Float Bool where
  run value := some value.isInf
  correct value := by rw [float_isInf]; exact RepresentsValue.some _

theorem float_isInfSign (native : Primitives.Native) [FloatingClassification]
    (value : Float) (sign : Int64) :
    Primitives.apply native .isInfSign [reflect value, reflect sign] =
      .ok (reflect (value.isInfSign sign.toInt)) := by
  change Except.ok (Value.boolean _) = Except.ok (Value.boolean _)
  by_cases positive : 0 < sign.toInt
  · have nonnegative : 0 ≤ sign.toInt := by omega
    have notNonpositive : ¬ sign.toInt ≤ 0 := by omega
    simp [positive, nonnegative, notNonpositive, Float.isInfSign,
      FloatingClassification.positive]
  · by_cases negative : sign.toInt < 0
    · have nonpositive : sign.toInt ≤ 0 := by omega
      have notNonnegative : ¬ 0 ≤ sign.toInt := by omega
      simp [positive, negative, nonpositive, notNonnegative, Float.isInfSign,
        FloatingClassification.negative]
    · have zero : sign.toInt = 0 := by omega
      simp [zero, Float.isInfSign, FloatingClassification.infinite]

instance (native : Primitives.Native) [FloatingClassification] :
    Binary native .isInfSign Float Int64 Bool where
  run value sign := some (value.isInfSign sign.toInt)
  correct value sign := by rw [float_isInfSign]; exact RepresentsValue.some _

instance (native : Primitives.Native) [FloatingClassification] :
    Binary native .isInf Float Int64 Bool where
  run value sign := some (value.isInfSign sign.toInt)
  correct value sign := float_isInfSign native value sign ▸ RepresentsValue.some _

end Cel.Source.Compiler
