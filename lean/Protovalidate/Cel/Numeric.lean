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

end Cel.Numeric
