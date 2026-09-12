module

public import Protovalidate.Cel.SourceProof
public import Protovalidate.Cel.SourcePrimitiveLaws

@[expose] public section

namespace Cel.Source

namespace Compiler

@[simp] theorem float_addOk (a b : Float) : Cel.addOk a b = true := rfl
@[simp] theorem float_subOk (a b : Float) : Cel.subOk a b = true := rfl
@[simp] theorem float_mulOk (a b : Float) : Cel.mulOk a b = true := rfl
@[simp] theorem float_divOk (a b : Float) : Cel.divOk a b = true := rfl
@[simp] theorem float_negOk (a : Float) : Cel.negOk a = true := rfl
@[simp] theorem float_toStringOk (a : Float) : Cel.toStringOk a = true := rfl
@[simp] theorem string_toStringOk (a : String) : Cel.toStringOk a = true := rfl
@[simp] theorem boolean_toStringOk (a : Bool) : Cel.toStringOk a = true := rfl
@[simp] theorem signed_toStringOk (a : Int64) : Cel.toStringOk a = true := rfl
@[simp] theorem unsigned_toStringOk (a : UInt64) : Cel.toStringOk a = true := rfl
@[simp] theorem signed_toIntOk (a : Int64) : Cel.toIntOk a = true := rfl
@[simp] theorem unsigned_toUIntOk (a : UInt64) : Cel.toUIntOk a = true := rfl
@[simp] theorem boolean_toBoolOk (a : Bool) : Cel.toBoolOk a = true := rfl

@[simp] theorem exists_mapped_observation (value : Option α) (convert : α → β) (predicate : β → Prop) :
    (∃ actual, (∃ original, value = some original ∧ convert original = actual) ∧ predicate actual) ↔
      ∃ original, value = some original ∧ predicate (convert original) := by
  constructor
  · rintro ⟨_, ⟨original, observed, rfl⟩, accepted⟩
    exact ⟨original, observed, accepted⟩
  · rintro ⟨original, observed, accepted⟩
    exact ⟨convert original, ⟨original, observed, rfl⟩, accepted⟩

class Unary (native : Primitives.Native) (operation : Primitive)
    (α : Type) (β : outParam Type) [Reflect α] [Reflect β] where
  run : α → Option β
  correct : ∀ value, RepresentsValue (run value)
    (Primitives.apply native operation [reflect value])

class Binary (native : Primitives.Native) (operation : Primitive)
    (α β : Type) (γ : outParam Type) [Reflect α] [Reflect β] [Reflect γ] where
  run : α → β → Option γ
  correct : ∀ left right, RepresentsValue (run left right)
    (Primitives.apply native operation [reflect left, reflect right])

class AsList (α : Type) (β : outParam Type) [Reflect α] [Reflect β] where
  toList : α → List β
  correct : ∀ value, reflect (toList value) = reflect value

class Index (native : Primitives.Native) (α β : Type) (γ : outParam Type)
    [Reflect α] [Reflect β] [Reflect γ] where
  run : α → β → Option γ
  correct : ∀ value position, RepresentsValue (run value position)
    (Cel.Source.index native (reflect value) (reflect position))

theorem array_index_represents (native : Primitives.Native) [Reflect α]
    (values : Array α) (position : Int64) :
    RepresentsValue (values[position]?) (Cel.Source.index native (reflect values) (reflect position)) := by
  rw [Cel.Semantics.array_index_preserves]
  simp only [Cel.Source.index, reflect, Reflect.reflect, Cel.Semantics.index]
  split
  · exact RepresentsValue.error _
  · intro value
    simp [List.getElem?_map, toExcept]
    cases values[position.toNatClampNeg]? <;> simp

theorem list_index_represents (native : Primitives.Native) [Reflect α]
    (values : List α) (position : Int64) :
    RepresentsValue (values[position]?) (Cel.Source.index native (reflect values) (reflect position)) := by
  rw [Cel.Semantics.list_index_preserves]
  simp only [Cel.Source.index, reflect, Reflect.reflect, Cel.Semantics.index]
  split
  · exact RepresentsValue.error _
  · intro value
    simp [List.getElem?_map, toExcept]
    cases values[position.toNatClampNeg]? <;> simp

instance (native : Primitives.Native) [Reflect α] : Index native (Array α) Int64 α where
  run values position := values[position]?
  correct := array_index_represents native

instance (native : Primitives.Native) [Reflect α] : Index native (List α) Int64 α where
  run values position := values[position]?
  correct := list_index_represents native

def index [Reflect α] [Reflect β] [Reflect γ] [Index native α β γ]
    (receiver : ValueCertificate native environment fuel receiverSource α)
    (position : ValueCertificate native environment fuel positionSource β) :
    ValueCertificate native environment (fuel + 1)
      (.call "_[_]" none [receiverSource, positionSource]) γ :=
  receiver.index position (Index.run (native := native)) (Index.correct (native := native))

instance [Reflect α] : AsList (List α) α where
  toList := id
  correct _ := rfl

instance [Reflect α] : AsList (Array α) α where
  toList := Array.toList
  correct _ := rfl

def asList [Reflect α] [Reflect β] [AsList α β]
    (value : ValueCertificate native environment fuel source α) :
    ValueCertificate native environment fuel source (List β) :=
  value.map AsList.toList AsList.correct

@[simp] theorem asList_array [Reflect α] (values : Array α) :
    AsList.toList values = values.toList := rfl

@[simp] theorem asList_list [Reflect α] (values : List α) :
    AsList.toList values = values := rfl

@[simp] theorem bind_guard (condition : Prop) [Decidable condition]
    (value : α) (next : α → Option β) :
    (if condition then some value else none).bind next =
      if condition then next value else none := by
  by_cases condition <;> simp [*]

@[simp] theorem map_guard (condition : Prop) [Decidable condition]
    (value : α) (next : α → β) :
    (if condition then some value else none).map next =
      if condition then some (next value) else none := by
  by_cases condition <;> simp [*]

@[simp] theorem bounded_bmod_le (length : Nat) (bound : Int) :
    (length < 9223372036854775808 ∧ (length : Int).bmod Int64.size ≤ bound) ↔
      (length < 9223372036854775808 ∧ (length : Int) ≤ bound) := by
  apply and_congr_right
  intro inRange
  rw [← Int64.toInt_ofNat', Int64.toInt_ofNat_of_lt inRange]

theorem bounded_bmod (length : Nat) (inRange : length < 9223372036854775808) :
    (length : Int).bmod Int64.size = length := by
  rw [← Int64.toInt_ofNat', Int64.toInt_ofNat_of_lt inRange]

@[simp] theorem bounded_ofNat_eq_zero (length : Nat) (inRange : length < 9223372036854775808) :
    Int64.ofNat length = 0 ↔ length = 0 := by
  rw [← Int64.toInt_inj, Int64.toInt_ofNat_of_lt inRange]
  simp

@[simp] theorem option_guard (value : Option α) (predicate : α → Prop) :
    (if present : value.isSome then predicate (value.get present) else False) ↔
      ∃ actual, value = some actual ∧ predicate actual := by
  cases value <;> simp

@[simp] theorem option_boolean (value : Option α) (predicate : α → Bool) (expected : Bool) :
    (value.bind fun actual => some (predicate actual)) = some expected ↔
      ∃ actual, value = some actual ∧ predicate actual = expected := by
  cases value <;> simp

@[simp] theorem option_exists_get (value : Option α) (present : value.isSome)
    (predicate : α → Prop) :
    (∃ actual, value = some actual ∧ predicate actual) ↔ predicate (value.get present) := by
  cases value with
  | none => cases present
  | some actual => simp

def unary [Reflect α] [Reflect β]
    (argument : ValueCertificate native environment fuel source α)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Unary native operation α β] :
    ValueCertificate native environment (fuel + 1) (.call name none [source]) β :=
  argument.unary name operation recognized
    (Unary.run (native := native) (operation := operation))
    (Unary.correct (native := native) (operation := operation))

def binary [Reflect α] [Reflect β] [Reflect γ]
    (left : ValueCertificate native environment fuel leftSource α)
    (right : ValueCertificate native environment fuel rightSource β)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Binary native operation α β γ] :
    ValueCertificate native environment (fuel + 1) (.call name none [leftSource, rightSource]) γ :=
  left.binary right name operation recognized
    (Binary.run (native := native) (operation := operation))
    (Binary.correct (native := native) (operation := operation))

def memberUnary [Reflect α] [Reflect β]
    (argument : ValueCertificate native environment fuel source α)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Unary native operation α β] :
    ValueCertificate native environment (fuel + 1) (.call name (some source) []) β :=
  argument.memberUnary name operation recognized
    (Unary.run (native := native) (operation := operation))
    (Unary.correct (native := native) (operation := operation))

def memberBinary [Reflect α] [Reflect β] [Reflect γ]
    (left : ValueCertificate native environment fuel leftSource α)
    (right : ValueCertificate native environment fuel rightSource β)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Binary native operation α β γ] :
    ValueCertificate native environment (fuel + 1) (.call name (some leftSource) [rightSource]) γ :=
  left.memberBinary right name operation recognized
    (Binary.run (native := native) (operation := operation))
    (Binary.correct (native := native) (operation := operation))

instance (native : Primitives.Native) : Binary native .add Int64 Int64 Int64 where
  run a b := if Cel.addOk a b then some (a + b) else none
  correct := Primitives.signed_add_represents native

instance (native : Primitives.Native) : Binary native .sub Int64 Int64 Int64 where
  run a b := if Cel.subOk a b then some (a - b) else none
  correct := Primitives.signed_sub_represents native

instance (native : Primitives.Native) : Binary native .mul Int64 Int64 Int64 where
  run a b := if Cel.mulOk a b then some (a * b) else none
  correct := Primitives.signed_mul_represents native

instance (native : Primitives.Native) : Binary native .div Int64 Int64 Int64 where
  run a b := if Cel.divOk a b then some (a / b) else none
  correct := Primitives.signed_div_represents native

instance (native : Primitives.Native) : Binary native .mod Int64 Int64 Int64 where
  run a b := if Cel.modOk a b then some (a % b) else none
  correct := Primitives.signed_mod_represents native

instance (native : Primitives.Native) : Unary native .neg Int64 Int64 where
  run value := if Cel.negOk value then some (-value) else none
  correct := Primitives.signed_neg_represents native

instance (native : Primitives.Native) : Binary native .add UInt64 UInt64 UInt64 where
  run a b := if Cel.addOk a b then some (a + b) else none
  correct := Primitives.unsigned_add_represents native

instance (native : Primitives.Native) : Binary native .sub UInt64 UInt64 UInt64 where
  run a b := if Cel.subOk a b then some (a - b) else none
  correct := Primitives.unsigned_sub_represents native

instance (native : Primitives.Native) : Binary native .mul UInt64 UInt64 UInt64 where
  run a b := if Cel.mulOk a b then some (a * b) else none
  correct := Primitives.unsigned_mul_represents native

instance (native : Primitives.Native) : Binary native .div UInt64 UInt64 UInt64 where
  run a b := if Cel.divOk a b then some (a / b) else none
  correct := Primitives.unsigned_div_represents native

instance (native : Primitives.Native) : Binary native .mod UInt64 UInt64 UInt64 where
  run a b := if Cel.modOk a b then some (a % b) else none
  correct := Primitives.unsigned_mod_represents native

instance (native : Primitives.Native) : Binary native .less Int64 Int64 Bool where
  run a b := some (decide (a < b))
  correct a b := by rw [Primitives.signed_less]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .lessEqual Int64 Int64 Bool where
  run a b := some (decide (a ≤ b))
  correct a b := by rw [Primitives.signed_lessEqual]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greater Int64 Int64 Bool where
  run a b := some (decide (a > b))
  correct a b := by rw [Primitives.signed_greater]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greaterEqual Int64 Int64 Bool where
  run a b := some (decide (a ≥ b))
  correct a b := by rw [Primitives.signed_greaterEqual]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .equal Int64 Int64 Bool where
  run a b := some (decide (a = b))
  correct a b := by rw [Primitives.signed_equal]; exact RepresentsValue.some _

theorem unsigned_less (native : Primitives.Native) (a b : UInt64) :
    Primitives.apply native .less [reflect a, reflect b] = .ok (reflect (decide (a < b))) := by
  simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
    Primitives.Number.compare, bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_lt, UInt64.lt_iff_toNat_lt]

theorem unsigned_lessEqual (native : Primitives.Native) (a b : UInt64) :
    Primitives.apply native .lessEqual [reflect a, reflect b] = .ok (reflect (decide (a ≤ b))) := by
  simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
    Primitives.Number.compare, bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_ne_gt, UInt64.le_iff_toNat_le]

theorem unsigned_greater (native : Primitives.Native) (a b : UInt64) :
    Primitives.apply native .greater [reflect a, reflect b] = .ok (reflect (decide (a > b))) := by
  simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
    Primitives.Number.compare, bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_gt, UInt64.lt_iff_toNat_lt]

theorem unsigned_greaterEqual (native : Primitives.Native) (a b : UInt64) :
    Primitives.apply native .greaterEqual [reflect a, reflect b] = .ok (reflect (decide (a ≥ b))) := by
  simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
    Primitives.Number.compare, bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_ne_lt, UInt64.le_iff_toNat_le]

theorem unsigned_equal (native : Primitives.Native) (a b : UInt64) :
    Primitives.apply native .equal [reflect a, reflect b] = .ok (reflect (decide (a = b))) := by
  simp [Primitives.apply, reflect, Reflect.reflect, Primitives.equal, Primitives.depth,
    Primitives.equalAt, Primitives.Number.equal, Primitives.Number.compare,
    bind, Except.bind, pure, Except.pure]
  apply Bool.eq_iff_iff.mpr
  simp
  constructor
  · intro same
    exact UInt64.toNat.inj (Int.ofNat.inj same)
  · intro same
    cases same
    rfl

instance (native : Primitives.Native) : Binary native .less UInt64 UInt64 Bool where
  run a b := some (decide (a < b))
  correct a b := by rw [unsigned_less]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .lessEqual UInt64 UInt64 Bool where
  run a b := some (decide (a ≤ b))
  correct a b := by rw [unsigned_lessEqual]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greater UInt64 UInt64 Bool where
  run a b := some (decide (a > b))
  correct a b := by rw [unsigned_greater]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greaterEqual UInt64 UInt64 Bool where
  run a b := some (decide (a ≥ b))
  correct a b := by rw [unsigned_greaterEqual]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .equal UInt64 UInt64 Bool where
  run a b := some (decide (a = b))
  correct a b := by rw [unsigned_equal]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .equal Bool Bool Bool where
  run a b := some (a == b)
  correct a b := by rw [Primitives.boolean_equal]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .equal String String Bool where
  run a b := some (a == b)
  correct a b := by rw [Primitives.string_equal]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .add String String String where
  run a b := some (a + b)
  correct a b := by rw [Primitives.string_concat]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .contains String String Bool where
  run a b := some (Cel.contains a b)
  correct a b := by rw [Primitives.string_contains]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .startsWith String String Bool where
  run a b := some (a.startsWith b)
  correct a b := by rw [Primitives.string_startsWith]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .endsWith String String Bool where
  run a b := some (a.endsWith b)
  correct a b := by rw [Primitives.string_endsWith]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .size String Int64 where
  run value := if value.length < 9223372036854775808 then some (Int64.ofNat value.length) else none
  correct := Primitives.string_size_represents native

instance (native : Primitives.Native) : Unary native .size ByteArray Int64 where
  run value := if value.size < 9223372036854775808 then some (Int64.ofNat value.size) else none
  correct value := by
    change RepresentsValue _ (Primitives.signedResult (Cel.Semantics.Signed64.checked value.toList.length))
    rw [Primitives.bytes_toList_size, ← Cel.Semantics.Signed64.size_preserves]
    simpa only [apply_ite, Option.map_some, Option.map_none] using
      Primitives.signedResult_represents (if value.size < 9223372036854775808 then
        some (Int64.ofNat value.size) else none) .overflow

instance [Reflect α] (native : Primitives.Native) : Unary native .size (Array α) Int64 where
  run value := if value.size < 9223372036854775808 then some (Int64.ofNat value.size) else none
  correct := Primitives.array_size_represents native

instance (native : Primitives.Native) : Unary native .toBool Bool Bool where
  run value := some (Cel.toBool value)
  correct value := by rw [Primitives.boolean_toBool]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toString String String where
  run value := some (Cel.toString value)
  correct value := by rw [Primitives.string_toString]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toString Bool String where
  run value := some (Cel.toString value)
  correct value := by rw [Primitives.boolean_toString]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toString Int64 String where
  run value := some (Cel.toString value)
  correct value := by rw [Primitives.signed_toString]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toString UInt64 String where
  run value := some (Cel.toString value)
  correct value := by rw [Primitives.unsigned_toString]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toBytes String ByteArray where
  run value := some value.toUTF8
  correct value := by rw [Primitives.string_toBytes]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toInt Int64 Int64 where
  run value := some (Cel.toInt value)
  correct value := by rw [Primitives.signed_toInt]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toUInt UInt64 UInt64 where
  run value := some (Cel.toUInt value)
  correct value := by rw [Primitives.unsigned_toUInt]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Unary native .toInt String Int64 where
  run value := if Cel.toIntOk value then some (Cel.toInt value) else none
  correct := Primitives.string_toInt_represents native

instance (native : Primitives.Native) : Unary native .toUInt String UInt64 where
  run value := if Cel.toUIntOk value then some (Cel.toUInt value) else none
  correct := Primitives.string_toUInt_represents native

instance (native : Primitives.Native) : Unary native .toBool String Bool where
  run value := if Cel.toBoolOk value then some (Cel.toBool value) else none
  correct := Primitives.string_toBool_represents native

instance (native : Primitives.Native) : Unary native .toString ByteArray String where
  run value := if Cel.toStringOk value then some (Cel.toString value) else none
  correct := Primitives.bytes_toString_represents native

instance (native : Primitives.Native) : Unary native .toInt UInt64 Int64 where
  run value := if Cel.toIntOk value then some (Cel.toInt value) else none
  correct := Primitives.unsigned_toInt_represents native

instance (native : Primitives.Native) : Unary native .toUInt Int64 UInt64 where
  run value := if Cel.toUIntOk value then some (Cel.toUInt value) else none
  correct := Primitives.signed_toUInt_represents native

instance (native : Primitives.Native) : Binary native .add ByteArray ByteArray ByteArray where
  run a b := some (a + b)
  correct a b := by rw [Primitives.bytes_concat]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .equal ByteArray ByteArray Bool where
  run a b := some (decide (a = b))
  correct a b := by rw [Primitives.bytes_equal]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .startsWith ByteArray ByteArray Bool where
  run a b := some (a.startsWith b)
  correct a b := by rw [Primitives.bytes_startsWith]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .endsWith ByteArray ByteArray Bool where
  run a b := some (a.endsWith b)
  correct a b := by rw [Primitives.bytes_endsWith]; exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .contains ByteArray ByteArray Bool where
  run a b := some (Cel.contains a b)
  correct a b := by rw [Primitives.bytes_contains]; exact RepresentsValue.some _

end Compiler

/-- Original signed source addition followed by comparison, including overflow
rejection. Both the raw tree and the emitted dependent guard are present. -/
theorem signed_add_positive (native : Primitives.Native) (environment : Environment)
    (x : Int64) (observed : environment "this" = some (reflect x)) :
    (if Cel.addOk x (1 : Int64) then x + 1 > 0 else False) ↔
      accepts (eval native 3 environment
        (.call "_>_" none [
          .call "_+_" none [.ident "this", .literal (.signed 1)],
          .literal (.signed 0)])) := by
  let input := ValueCertificate.input native environment 0 "this" x observed
  let one := ValueCertificate.literal native environment 0 (.signed 1) (1 : Int64) rfl
  let added := Compiler.binary input one "_+_" .add rfl
  let zero := ValueCertificate.literal native environment 1 (.signed 0) (0 : Int64) rfl
  let compared := Compiler.binary added zero "_>_" .greater rfl
  have certificate := compared.boolean.acceptance
  apply Iff.trans ?_ certificate
  dsimp only [compared, added, input, one, zero, ValueCertificate.boolean,
    Compiler.binary, Compiler.Binary.run, ValueCertificate.binary, ValueCertificate.input,
    ValueCertificate.literal]
  by_cases defined : Cel.addOk x (1 : Int64) <;> simp [defined]

end Cel.Source
