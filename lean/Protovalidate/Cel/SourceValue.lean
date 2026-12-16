module

public import Std.Data.HashMap

@[expose] public section

namespace Cel.Source

/-- Lean's binary64 model has one NaN. Preserve both signed zeros and both
infinities when interpreting a raw CEL or descriptor bit pattern. -/
def nanBits (bits : UInt64) : Prop :=
  bits.toNat / 2^52 % 2048 = 2047 ∧ bits.toNat % 2^52 ≠ 0

instance (bits : UInt64) : Decidable (nanBits bits) := by unfold nanBits; infer_instance

def canonicalDouble (bits : UInt64) : UInt64 :=
  if nanBits bits then 0x7ff8000000000000 else bits

def negateDouble (bits : UInt64) : UInt64 :=
  if nanBits bits then 0x7ff8000000000000 else bits ^^^ 0x8000000000000000

/-- CEL observations do not use generated Lean carriers. Integer arithmetic
uses mathematical values; double observations retain their exact IEEE bits.
An object slot stores `(descriptorName, present, valueOrDefault)`. -/
inductive Value where
  | null
  | boolean (value : Bool)
  | signed (value : Int)
  | unsigned (value : Nat)
  | double (bits : UInt64)
  | string (value : String)
  | bytes (value : List UInt8)
  | list (values : List Value)
  | map (entries : List (Value × Value))
  | object (typeName : String) (fields : List (String × Bool × Value))
  /-- An absent message's protobuf default, expanded by descriptor lookup only
  when a field is selected. This keeps recursive message defaults finite. -/
  | defaultObject (typeName : String)
  | timestamp (nanoseconds : Int)
  | duration (nanoseconds : Int)
  deriving Repr

inductive Fault where
  | typeMismatch
  | missingValue
  | overflow
  | divisionByZero
  | invalidFormat
  | duplicateKey
  | exhausted
  deriving Repr, DecidableEq

abbrev Result := Except Fault Value
abbrev Environment := String → Option Value

def Environment.bind (environment : Environment) (name : String) (value : Value) : Environment :=
  fun key => if key = name then some value else environment key

def Value.field? : Value → String → Option (Bool × Value)
  | .object _ fields, name =>
      (fields.find? (fun field => field.1 == name)).map (·.2)
  | _, _ => none

def Value.asBoolean : Value → Option Bool
  | .boolean value => some value
  | _ => none

/-- A rule accepts only a successful Boolean true; false, NULL, other values,
and every evaluation error reject it. -/
def accepts : Result → Prop
  | .ok (.boolean true) => True
  | _ => False

/-- Native-to-source scalarization. Generated message instances state the
descriptor/presence/default correspondence; this class alone asserts no law
about protobuf decoding or external data. Used only by proof-side modules. -/
class Reflect (α : Type u) where
  reflect : α → Value

def reflect [Reflect α] (value : α) : Value := Reflect.reflect value

instance : Reflect Bool := ⟨.boolean⟩
instance : Reflect Int32 := ⟨fun value => .signed value.toInt⟩
instance : Reflect Int64 := ⟨fun value => .signed value.toInt⟩
instance : Reflect UInt32 := ⟨fun value => .unsigned value.toNat⟩
instance : Reflect UInt64 := ⟨fun value => .unsigned value.toNat⟩
instance : Reflect String := ⟨.string⟩
instance : Reflect ByteArray := ⟨fun value => .bytes value.toList⟩
instance : Reflect Float := ⟨fun value => .double value.toBits⟩
instance : Reflect Float32 := ⟨fun value => .double value.toFloat.toBits⟩
instance [Reflect α] : Reflect (Option α) :=
  ⟨fun value => value.map reflect |>.getD .null⟩
instance [Reflect α] : Reflect (List α) :=
  ⟨fun values => .list (values.map reflect)⟩
instance [Reflect α] : Reflect (Array α) :=
  ⟨fun values => .list (values.toList.map reflect)⟩
instance [BEq κ] [Hashable κ] [Reflect κ] [Reflect ν] : Reflect (Std.HashMap κ ν) :=
  ⟨fun values => .map (values.toList.map fun (key, value) => (reflect key, reflect value))⟩

theorem bind_same (environment : Environment) (name : String) (value : Value) :
    environment.bind name value name = some value := by simp [Environment.bind]

theorem bind_other (environment : Environment) (name other : String) (value : Value)
    (different : other ≠ name) : environment.bind name value other = environment other := by
  simp [Environment.bind, different]

end Cel.Source
