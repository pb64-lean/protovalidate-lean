module

@[expose] public section

namespace Cel.Numeric

/-- CEL numeric observations retain integer precision and IEEE binary64 bits. -/
inductive Value where
  | signed (value : Int)
  | unsigned (value : Nat)
  | double (bits : UInt64)
  deriving Repr, DecidableEq

def ofInt64 (value : Int64) : Value := .signed value.toInt
def ofUInt64 (value : UInt64) : Value := .unsigned value.toNat
def ofFloat (value : Float) : Value := .double value.toBits

/-- A finite binary64 value is an exact ratio, including signed zero.
NaN remains distinct from either infinity. -/
inductive Number where
  | finite (numerator : Int) (denominator : Nat)
  | negativeInfinity | positiveInfinity | nan
  deriving Repr, DecidableEq

def doubleNumber (bits : UInt64) : Number :=
  let raw := bits.toNat
  let negative := raw / 9223372036854775808 != 0
  let exponent := raw / 4503599627370496 % 2048
  let fraction := raw % 4503599627370496
  if exponent = 2047 then
    if fraction != 0 then .nan
    else if negative then .negativeInfinity else .positiveInfinity
  else
    let mantissa := if exponent = 0 then fraction else fraction + 4503599627370496
    let power : Int := if exponent = 0 then -1074 else (exponent : Int) - 1075
    let numerator := if 0 ≤ power then mantissa * 2 ^ power.toNat else mantissa
    let denominator := if 0 ≤ power then 1 else 2 ^ (-power).toNat
    .finite (if negative then -(numerator : Int) else numerator) denominator

def number : Value → Number
  | .signed value => .finite value 1
  | .unsigned value => .finite value 1
  | .double bits => doubleNumber bits

/-- CEL-Go accepts a dynamic list position only after lossless conversion to
Int64. A negative position can never designate an element. -/
def listIndex? (position : Value) : Option Nat :=
  match number position with
  | .finite n d =>
    if 0 ≤ n ∧ n.toNat < 2^63 * d ∧ n.toNat % d = 0 then some (n.toNat / d) else none
  | _ => none

/-- CEL-Go tries a lossless signed conversion first, then unsigned.
Its checked signed conversion excludes both endpoints ±2^63. Compare
the exact ratio to avoid rounding large, distinct map keys together. -/
def doubleKey? (bits : UInt64) : Option (Int64 ⊕ UInt64) :=
  match doubleNumber bits with
  | .finite n d =>
    if n % (d : Int) ≠ 0 then none else
    let i := n / (d : Int)
    if -(2^63) < i ∧ i < 2^63 then some (.inl (Int64.ofInt i))
    else if 0 ≤ i ∧ i < 2^64 then some (.inr (UInt64.ofNat i.toNat))
    else none
  | _ => none

def lookupDouble? (key : Float) (signed : Int64 → Option α) (unsigned : UInt64 → Option α) :
    Option α :=
  match doubleKey? key.toBits with
  | some (.inl i) => signed i
  | some (.inr u) => unsigned u
  | none => none

/-- Keep array lookup constant-time even for a dynamic numeric position.
Normalize with the lookup laws in proofs, without reducing the entire
binary64 ratio (which may have denominator 2^1074) during guard splitting. -/
@[irreducible] def lookup? [GetElem? collection Nat α valid] (values : collection) (position : Value) : Option α :=
  (listIndex? position).bind fun i => values[i]?

/-- Round an integer magnitude to binary64, using nearest with ties to even. -/
def integerBits (negative : Bool) (magnitude : Nat) : UInt64 :=
  if magnitude = 0 then 0
  else
    let exponent := magnitude.log2
    let divisor := 2 ^ (exponent - 52)
    let quotient := magnitude / divisor
    let remainder := magnitude % divisor
    let rounded := quotient +
      if divisor < 2 * remainder || (divisor == 2 * remainder && quotient % 2 == 1) then 1 else 0
    let carry := 9007199254740992 ≤ rounded
    let exponent := exponent + if carry then 1 else 0
    let significand :=
      if exponent ≤ 52 then magnitude * 2 ^ (52 - exponent)
      else if carry then rounded / 2 else rounded
    let payload := if 1024 ≤ exponent then 9218868437227405312
      else (exponent + 1023) * 4503599627370496 + (significand - 4503599627370496)
    UInt64.ofNat (payload + if negative then 9223372036854775808 else 0)

def asDouble : Value → Number
  | .signed value => doubleNumber (integerBits (value < 0) value.natAbs)
  | .unsigned value => doubleNumber (integerBits false value)
  | .double bits => doubleNumber bits

/-- The pinned CEL numeric overload promotes an integer operand to binary64
when paired with a double. Signed/unsigned comparisons remain integral. -/
def comparisonNumbers (a b : Value) : Number × Number :=
  match a, b with
  | .double _, _ | _, .double _ => (asDouble a, asDouble b)
  | _, _ => (number a, number b)

def Number.compare : Number → Number → Option Ordering
  | .nan, _ | _, .nan => none
  | .negativeInfinity, .negativeInfinity | .positiveInfinity, .positiveInfinity => some .eq
  | .negativeInfinity, _ | _, .positiveInfinity => some .lt
  | .positiveInfinity, _ | _, .negativeInfinity => some .gt
  | .finite a ad, .finite b bd => some (Ord.compare (a * (bd : Int)) (b * (ad : Int)))

def compare (a b : Value) : Option Ordering :=
  let numbers := comparisonNumbers a b
  numbers.1.compare numbers.2
def orderOk (a b : Value) : Bool := (compare a b).isSome
def equal (a b : Value) : Bool := (compare a b).any (· == .eq)
def less (a b : Value) : Bool := (compare a b).any (· == .lt)
def lessEqual (a b : Value) : Bool := (compare a b).any (· != .gt)
def greater (a b : Value) : Bool := (compare a b).any (· == .gt)
def greaterEqual (a b : Value) : Bool := (compare a b).any (· != .lt)

/-- Key comparison for a traversal of an observed integer map. Convert
the query first, keeping comparisons with stored integers exact. -/
def doubleKeyEqual (key : Float) (candidate : Value) : Bool :=
  match doubleKey? key.toBits with
  | some (.inl i) => equal (ofInt64 i) candidate
  | some (.inr u) => equal (ofUInt64 u) candidate
  | none => false

end Cel.Numeric
