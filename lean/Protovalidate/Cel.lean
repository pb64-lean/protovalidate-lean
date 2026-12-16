module

public import Protovalidate.Cel.Regex
public import Protovalidate.Cel.Format
public import Protovalidate.Cel.Time
public import Protovalidate.Cel.Decimal
public import Protovalidate.Cel.ParseDouble
public import Protovalidate.Cel.Numeric
public import Protovalidate.Cel.Unique

/-!
Runtime shims backing the Lean expressions emitted by `cel2lean`.

The translator maps CEL operators and library calls onto core Lean wherever a
counterpart exists (`&&` → `∧`, `size()` → `.size`, `startsWith` →
`String.startsWith`, ...). This module supplies the remainder:

* dot-notation extensions where core Lean lacks the CEL name for a base type
  (`String.size`, `Array.Nodup`, `ByteArray.startsWith`, `String.isEmail`, ...);
* `Add` instances mirroring CEL's overloaded `+` (string/list/bytes concat);
* the `Cel` namespace for functions with no dot-notation home: the
  `Cel.Contains` typeclass (CEL `contains` is substring on strings but element
  on lists, and `String.contains` in core is `Char`-based), `Cel.regexMatch`
  (backed by the engine in `Protovalidate.Cel.Regex`), the type conversions,
  and `Cel.Timestamp`/`Cel.Duration` from `Protovalidate.Cel.Time`.
-/

@[expose] public section

/-! ## Dot-notation extensions on core types -/

/-- CEL `size(string)`: the number of Unicode code points (= `String.length`). -/
abbrev String.size (s : String) : Nat := s.length

/-- CEL `size(list)` for `List` (repeated fields are `Array`, covered by core
`Array.size`; this covers list results of intermediate expressions). -/
abbrev List.size (l : List α) : Nat := l.length

instance : GetElem (Array α) Int64 α
    (fun xs i => 0 ≤ i.toInt ∧ i.toInt.toNat < xs.size) where
  getElem xs i h := xs[i.toInt.toNat]'h.2

instance : GetElem (List α) Int64 α
    (fun xs i => 0 ≤ i.toInt ∧ i.toInt.toNat < xs.length) where
  getElem xs i h := xs[i.toInt.toNat]'h.2

/-- CEL `unique()` as the proposition a Lean author would state: pairwise
distinctness of the elements. Mirrors core `List.Nodup` for `Array`
(grpc-lean maps repeated fields to `Array`). -/
def Array.Nodup (xs : Array α) : Prop := xs.toList.Nodup

instance [DecidableEq α] (xs : Array α) : Decidable xs.Nodup :=
  inferInstanceAs (Decidable xs.toList.Nodup)

/-- protovalidate extends CEL `startsWith` to bytes. -/
def ByteArray.startsWith (b pre : ByteArray) : Bool :=
  decide (pre.size ≤ b.size) && b.extract 0 pre.size == pre

/-- protovalidate extends CEL `endsWith` to bytes. -/
def ByteArray.endsWith (b suf : ByteArray) : Bool :=
  decide (suf.size ≤ b.size) && b.extract (b.size - suf.size) b.size == suf

/-- CEL orders bytes lexicographically, comparing unsigned octets. -/
instance : Ord ByteArray := ⟨fun a b => compare a.toList b.toList⟩
instance : LT ByteArray := ⟨fun a b => compare a b = .lt⟩
instance : LE ByteArray := ⟨fun a b => ¬ b < a⟩
instance (a b : ByteArray) : Decidable (a < b) := inferInstanceAs (Decidable (compare a b = .lt))
instance (a b : ByteArray) : Decidable (a ≤ b) := inferInstanceAs (Decidable (¬ b < a))

/-- CEL `isInf(sign)`: infinity check restricted by sign (0 matches either). -/
def Float.isInfSign (x : Float) (sign : Int) : Bool :=
  if sign > 0 then x.isInf && decide (x > 0)
  else if sign < 0 then x.isInf && decide (x < 0)
  else x.isInf

/-- CEL `isInf(sign)` for `float` fields (`Float32`). -/
def Float32.isInfSign (x : Float32) (sign : Int) : Bool :=
  if sign > 0 then x.isInf && decide (x > 0)
  else if sign < 0 then x.isInf && decide (x < 0)
  else x.isInf

/-! ## CEL `+` overloads absent from core Lean

CEL `+` concatenates strings, bytes, and lists; Lean core spells these `++`.
Providing homogeneous `Add` instances keeps the translation uniform
(`this + '!'` emits `x + "!"`) and lets the `binop%` elaborator unify literal
element types (`x + #[1]`). -/

instance : Add String := ⟨(· ++ ·)⟩
instance : Add ByteArray := ⟨(· ++ ·)⟩
instance : Add (List α) := ⟨(· ++ ·)⟩
instance : Add (Array α) := ⟨(· ++ ·)⟩

namespace Cel

/-- A CEL lookup uses a 64-bit key. Only query the protobuf map when the
key survives conversion to the stored type and back. -/
def lookupInt32? (m : Std.HashMap Int32 α) (key : Int64) : Option α :=
  if key.toInt32.toInt64 == key then m[key.toInt32]? else none

def lookupUInt32? (m : Std.HashMap UInt32 α) (key : UInt64) : Option α :=
  if key.toUInt32.toUInt64 == key then m[key.toUInt32]? else none

/-- CEL map equality observes keys and values independently of insertion order. -/
def mapEqBy [BEq κ] [Hashable κ] (equal : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size && a.all fun k v => b[k]?.any (equal v)

/-! ## contains -/

/-- CEL `contains` dispatch: substring on `String`/`ByteArray` (protovalidate
extension), element containment on collections. -/
class Contains (γ : Type u) (α : Type v) where
  contains : γ → α → Bool

def contains [Contains γ α] (c : γ) (x : α) : Bool := Contains.contains c x

instance : Contains String String where
  -- splitOn yields > 1 piece iff the (non-empty) pattern occurs.
  contains s pat := pat.isEmpty || (s.splitOn pat).length != 1

instance [BEq α] : Contains (List α) α where
  contains l x := l.contains x

instance [BEq α] : Contains (Array α) α where
  contains l x := l.contains x

instance : Contains ByteArray ByteArray where
  contains h n :=
    n.size == 0 ||
      (decide (n.size ≤ h.size) &&
        (List.range (h.size - n.size + 1)).any fun i => h.extract i (i + n.size) == n)

/-! ## Type conversions (CEL `int()`, `uint()`, `double()`, `bool()`)

The value functions are total. Generated partial conversions check
definedness before using the value. -/

class ToInt (α : Type u) where
  toInt : α → Int64

def toInt [ToInt α] (a : α) : Int64 := ToInt.toInt a

instance : ToInt Int64 := ⟨id⟩
instance : ToInt Int32 := ⟨Int32.toInt64⟩
instance : ToInt UInt32 := ⟨fun x => x.toUInt64.toInt64⟩
instance : ToInt UInt64 := ⟨UInt64.toInt64⟩
instance : ToInt Float := ⟨Float.toInt64⟩
/-- Decimal signed integer syntax, including CEL's optional leading plus. -/
def parseIntString? (s : String) : Option Int :=
  match s.toList with
  | '+' :: rest => (String.ofList rest).toNat?.map Int.ofNat
  | _ => s.toInt?

instance : ToInt String := ⟨fun s => (parseIntString? s |>.map (Int64.ofInt)).getD 0⟩

/-- Definedness of CEL's conversion to a signed 64-bit integer. -/
class IntConversionOk (α : Type u) where
  valid : α → Bool

def toIntOk [IntConversionOk α] (a : α) : Bool := IntConversionOk.valid a

instance : IntConversionOk Int64 := ⟨fun _ => true⟩
instance : IntConversionOk Int32 := ⟨fun _ => true⟩
instance : IntConversionOk UInt32 := ⟨fun _ => true⟩
instance : IntConversionOk UInt64 := ⟨fun x => x.toNat < 2 ^ 63⟩
instance : IntConversionOk Float :=
  ⟨fun x => !x.isNaN && !x.isInf && -9223372036854775808.0 < x && x < 9223372036854775808.0⟩
instance : IntConversionOk String := ⟨fun s =>
  (parseIntString? s).any fun n => -2 ^ 63 ≤ n && n < 2 ^ 63⟩

/-- IEEE equality: NaN is unequal to every value, including itself. -/
def floatEq (a b : Float) : Bool := a == b

/-- An ordered CEL comparison is undefined when either operand is NaN. -/
def floatOrderOk (a b : Float) : Bool := !a.isNaN && !b.isNaN

class ToUInt (α : Type u) where
  toUInt : α → UInt64

def toUInt [ToUInt α] (a : α) : UInt64 := ToUInt.toUInt a

instance : ToUInt UInt64 := ⟨id⟩
instance : ToUInt UInt32 := ⟨UInt32.toUInt64⟩
instance : ToUInt Int32 := ⟨fun x => x.toInt64.toUInt64⟩
instance : ToUInt Int64 := ⟨Int64.toUInt64⟩
instance : ToUInt Float := ⟨Float.toUInt64⟩
instance : ToUInt String := ⟨fun s => (s.toNat?.map UInt64.ofNat).getD 0⟩

class UIntConversionOk (α : Type u) where
  valid : α → Bool

def toUIntOk [UIntConversionOk α] (a : α) : Bool := UIntConversionOk.valid a

instance : UIntConversionOk UInt64 := ⟨fun _ => true⟩
instance : UIntConversionOk UInt32 := ⟨fun _ => true⟩
instance : UIntConversionOk Int32 := ⟨fun x => 0 ≤ x⟩
instance : UIntConversionOk Int64 := ⟨fun x => 0 ≤ x⟩
instance : UIntConversionOk Float :=
  ⟨fun x => !x.isNaN && !x.isInf && 0.0 ≤ x && x < 18446744073709551616.0⟩
instance : UIntConversionOk String := ⟨fun s => s.toNat?.any (· < 2 ^ 64)⟩

/-- Keep dynamic double lookup on the ordinary checked integer paths. -/
def lookupDoubleInt64? (m : Std.HashMap Int64 α) (key : Float) : Option α :=
  Numeric.lookupDouble? key (fun i => m[i]?)
    (fun u => if toIntOk u then m[toInt u]? else none)

def lookupDoubleInt32? (m : Std.HashMap Int32 α) (key : Float) : Option α :=
  Numeric.lookupDouble? key (lookupInt32? m)
    (fun u => if toIntOk u then lookupInt32? m (toInt u) else none)

def lookupDoubleUInt64? (m : Std.HashMap UInt64 α) (key : Float) : Option α :=
  Numeric.lookupDouble? key (fun i => if toUIntOk i then m[toUInt i]? else none)
    (fun u => m[u]?)

def lookupDoubleUInt32? (m : Std.HashMap UInt32 α) (key : Float) : Option α :=
  Numeric.lookupDouble? key (fun i => if toUIntOk i then lookupUInt32? m (toUInt i) else none)
    (lookupUInt32? m)

class ToDouble (α : Type u) where
  toDouble : α → Float

def toDouble [ToDouble α] (a : α) : Float := ToDouble.toDouble a

instance : ToDouble Float := ⟨id⟩
instance : ToDouble Float32 := ⟨Float32.toFloat⟩
instance : ToDouble Int32 := ⟨fun x => x.toInt64.toFloat⟩
instance : ToDouble Int64 := ⟨Int64.toFloat⟩
instance : ToDouble UInt32 := ⟨fun x => x.toUInt64.toFloat⟩
instance : ToDouble UInt64 := ⟨UInt64.toFloat⟩
instance : ToDouble String := ⟨fun text => Float.ofBits ((Decimal.parseBits? text).getD 0)⟩

/-- Numeric conversion is total. Strings can fail on syntax or overflow. -/
class DoubleConversionOk (α : Type u) where
  valid : α → Bool

def toDoubleOk [DoubleConversionOk α] (a : α) : Bool := DoubleConversionOk.valid a

instance : DoubleConversionOk Float := ⟨fun _ => true⟩
instance : DoubleConversionOk Float32 := ⟨fun _ => true⟩
instance : DoubleConversionOk Int32 := ⟨fun _ => true⟩
instance : DoubleConversionOk Int64 := ⟨fun _ => true⟩
instance : DoubleConversionOk UInt32 := ⟨fun _ => true⟩
instance : DoubleConversionOk UInt64 := ⟨fun _ => true⟩
instance : DoubleConversionOk String := ⟨fun text => (Decimal.parseBits? text).isSome⟩

class ToBool (α : Type u) where
  toBool : α → Bool

def toBool [ToBool α] (a : α) : Bool := ToBool.toBool a

instance : ToBool Bool := ⟨id⟩
instance : ToBool String :=
  ⟨fun s => s == "1" || s == "t" || s == "T" || s == "true" || s == "TRUE" || s == "True"⟩

class BoolConversionOk (α : Type u) where
  valid : α → Bool

def toBoolOk [BoolConversionOk α] (a : α) : Bool := BoolConversionOk.valid a

instance : BoolConversionOk Bool := ⟨fun _ => true⟩
instance : BoolConversionOk String := ⟨fun s =>
  toBool s || s == "0" || s == "f" || s == "F" ||
    s == "false" || s == "FALSE" || s == "False"⟩

class StringConversion (α : Type u) where
  value : α → String
  valid : α → Bool := fun _ => true

def toString [StringConversion α] (a : α) : String := StringConversion.value a
def toStringOk [StringConversion α] (a : α) : Bool := StringConversion.valid a

instance : StringConversion String where value := id
instance : StringConversion Bool where value := ToString.toString
instance : StringConversion Int32 where value := ToString.toString
instance : StringConversion Int64 where value := ToString.toString
instance : StringConversion UInt32 where value := ToString.toString
instance : StringConversion UInt64 where value := ToString.toString
instance : StringConversion Nat where value := ToString.toString
instance : StringConversion Float where value := Decimal.formatFloat
instance : StringConversion Float32 where value := fun a => Decimal.formatFloat a.toFloat
instance : StringConversion ByteArray where
  value a := (String.fromUTF8? a).getD ""
  valid a := (String.fromUTF8? a).isSome

/-! ## Arithmetic error side-conditions (CEL overflow semantics)

CEL integer arithmetic is 64-bit and *errors* on overflow — and an erroring
rule is not satisfied — while Lean's fixed-width arithmetic wraps. The
translator therefore guards every `+`/`-`/`*`/unary `-` whose result could
diverge with an `ArithOk`/`NegOk` side-condition: the guard computes the exact
result in unbounded `Int`/`Nat` and demands it stays in the CEL domain, so an
overflowing evaluation makes the guarded proposition `False` (matching
error ⇒ fail). Types whose CEL arithmetic cannot error (floats, string/bytes/
list concatenation, timestamp/duration in this model) use the default `true`
conditions.

The `Int32`/`UInt32` instances demand the result fits the *32-bit* type, which
is conservatively stricter than CEL (an intermediate in `(2^31, 2^63)` fails
here but not in CEL) — sound, never accepting a value CEL rejects. They are
only reached where the generator could *not* resolve the operand's proto type
(comprehension binders, indexed elements): when it can, it lifts the operand
to CEL's own width first (`x.toInt64`), so the guard picks the `Int64`/`UInt64`
instance below and is CEL-exact. `Nat` (the type of `size()` results) cannot
overflow in Lean, but its subtraction truncates at zero where CEL goes
negative, hence `subOk := b ≤ a`. Division and modulo guard zero divisors and
the signed minimum divided by minus one, including CEL's remainder overflow
case. The value operations then use truncation toward zero. -/

/-- Homogeneous arithmetic side-conditions for one operand type. -/
class HomArithOk (α : Type u) where
  addOk : α → α → Bool := fun _ _ => true
  subOk : α → α → Bool := fun _ _ => true
  mulOk : α → α → Bool := fun _ _ => true
  divOk : α → α → Bool := fun _ _ => true
  modOk : α → α → Bool := fun _ _ => true

/-- Deciding a guarded proposition `if h : g then P h else False` (the shape
the translator emits for indexing bounds and arithmetic side-conditions):
decide the guard first and only touch the branch that is actually taken. -/
instance (priority := high) {c : Prop} {t : c → Prop} {e : ¬c → Prop} [dc : Decidable c]
    [dt : (h : c) → Decidable (t h)] [de : (h : ¬c) → Decidable (e h)] :
    Decidable (dite c t e) :=
  match dc with
  | .isTrue h => dt h
  | .isFalse h => de h

/-- Heterogeneous dispatch (mirrors `HAdd`/`HSub` mixes such as
timestamp ± duration). The homogeneous bridge below is a `default_instance`,
so a literal operand's still-unknown type defaults to the anchored operand's
type (`Cel.mulOk x 2` types `2` from `x`). -/
class ArithOk (α : Type u) (β : Type v) where
  addOk : α → β → Bool := fun _ _ => true
  subOk : α → β → Bool := fun _ _ => true
  mulOk : α → β → Bool := fun _ _ => true
  divOk : α → β → Bool := fun _ _ => true
  modOk : α → β → Bool := fun _ _ => true

@[default_instance] instance [HomArithOk α] : ArithOk α α where
  addOk := HomArithOk.addOk
  subOk := HomArithOk.subOk
  mulOk := HomArithOk.mulOk
  divOk := HomArithOk.divOk
  modOk := HomArithOk.modOk

class NegOk (α : Type u) where
  negOk : α → Bool := fun _ => true

/-- CEL `a + b` evaluates without error. -/
def addOk [ArithOk α β] (a : α) (b : β) : Bool := ArithOk.addOk a b
/-- CEL `a - b` evaluates without error. -/
def subOk [ArithOk α β] (a : α) (b : β) : Bool := ArithOk.subOk a b
/-- CEL `a * b` evaluates without error. -/
def mulOk [ArithOk α β] (a : α) (b : β) : Bool := ArithOk.mulOk a b
/-- CEL integer division is defined (including its overflow check). -/
def divOk [ArithOk α β] (a : α) (b : β) : Bool := ArithOk.divOk a b
/-- CEL integer remainder is defined (including its overflow check). -/
def modOk [ArithOk α β] (a : α) (b : β) : Bool := ArithOk.modOk a b
/-- CEL `-a` evaluates without error. -/
def negOk [NegOk α] (a : α) : Bool := NegOk.negOk a

def int64Range (r : Int) : Bool :=
  Int64.minValue.toInt ≤ r && r ≤ Int64.maxValue.toInt

def int32Range (r : Int) : Bool :=
  Int32.minValue.toInt ≤ r && r ≤ Int32.maxValue.toInt

instance : HomArithOk Int64 where
  addOk a b := int64Range (a.toInt + b.toInt)
  subOk a b := int64Range (a.toInt - b.toInt)
  mulOk a b := int64Range (a.toInt * b.toInt)
  divOk a b := b != 0 && !(a == Int64.minValue && b == -1)
  modOk a b := b != 0 && !(a == Int64.minValue && b == -1)

instance : NegOk Int64 where
  negOk a := int64Range (-a.toInt)

instance : HomArithOk Int32 where
  addOk a b := int32Range (a.toInt + b.toInt)
  subOk a b := int32Range (a.toInt - b.toInt)
  mulOk a b := int32Range (a.toInt * b.toInt)
  divOk a b := b != 0 && !(a == Int32.minValue && b == -1)
  modOk a b := b != 0 && !(a == Int32.minValue && b == -1)

instance : NegOk Int32 where
  negOk a := int32Range (-a.toInt)

instance : HomArithOk UInt64 where
  addOk a b := decide (a.toNat + b.toNat < 2 ^ 64)
  subOk a b := decide (b ≤ a)
  mulOk a b := decide (a.toNat * b.toNat < 2 ^ 64)
  divOk _ b := b != 0
  modOk _ b := b != 0

instance : HomArithOk UInt32 where
  addOk a b := decide (a.toNat + b.toNat < 2 ^ 32)
  subOk a b := decide (b ≤ a)
  mulOk a b := decide (a.toNat * b.toNat < 2 ^ 32)
  divOk _ b := b != 0
  modOk _ b := b != 0

/-- `Nat` results (`size()`): Lean `Nat` cannot overflow (and real sizes stay
far below 2^63), but truncating subtraction must fail where CEL goes negative. -/
instance : HomArithOk Nat where
  subOk a b := decide (b ≤ a)
  divOk _ b := b != 0
  modOk _ b := b != 0

instance : HomArithOk Float := {}
instance : NegOk Float := {}
instance : HomArithOk Float32 := {}
instance : NegOk Float32 := {}
instance : HomArithOk String := {}
instance : HomArithOk ByteArray := {}
instance : HomArithOk (List α) := {}
instance : HomArithOk (Array α) := {}

instance : HomArithOk Timestamp where
  -- CEL-Go scales the whole seconds before adding the fractional difference.
  subOk a b := a.valid && b.valid &&
    google.protobuf.Duration.inRange ((a.seconds.toInt - b.seconds.toInt) * 1000000000) &&
    google.protobuf.Duration.inRange (a.toTotalNanos - b.toTotalNanos)
instance : ArithOk Timestamp Duration where
  addOk a b := a.valid && b.valid && google.protobuf.Timestamp.inRange (a.toTotalNanos + b.toTotalNanos)
  -- Subtraction first negates the duration, which can overflow at Int64.min.
  subOk a b := a.valid && b.valid && google.protobuf.Duration.inRange (-b.toTotalNanos) &&
    google.protobuf.Timestamp.inRange (a.toTotalNanos - b.toTotalNanos)
instance : ArithOk Duration Timestamp where
  addOk a b := a.valid && b.valid && google.protobuf.Timestamp.inRange (a.toTotalNanos + b.toTotalNanos)
instance : HomArithOk Duration where
  addOk a b := a.valid && b.valid && google.protobuf.Duration.inRange (a.toTotalNanos + b.toTotalNanos)
  subOk a b := a.valid && b.valid && google.protobuf.Duration.inRange (a.toTotalNanos - b.toTotalNanos)
instance : NegOk Duration where
  negOk a := a.valid && google.protobuf.Duration.inRange (-a.toTotalNanos)

end Cel

/-! ## protovalidate string predicates (dot notation)

`this.isEmail()` emits `x.isEmail`, so the names live in the `String`
namespace; implementations follow protovalidate's grammars
(`Protovalidate.Cel.Format`). -/

def String.isEmail (s : String) : Bool := Cel.Format.isEmail s
def String.isHostname (s : String) : Bool := Cel.Format.isHostname s
def String.isUri (s : String) : Bool := Cel.Format.isUri s
def String.isUriRef (s : String) : Bool := Cel.Format.isUriRef s
def String.isIp (s : String) (version : Int := 0) : Bool := Cel.Format.isIp s version
def String.isIpPrefix (s : String) (version : Int := 0) (strict : Bool := false) : Bool :=
  Cel.Format.isIpPrefix s version strict
def String.isHostAndPort (s : String) (portRequired : Bool) : Bool :=
  Cel.Format.isHostAndPort s portRequired
