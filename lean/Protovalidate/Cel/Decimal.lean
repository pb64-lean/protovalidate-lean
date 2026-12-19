module

@[expose] public section

namespace Cel.Decimal

structure Ratio where
  numerator : Nat
  denominator : Nat

def binaryRatio (mantissa : Nat) (exponent : Int) : Ratio :=
  if exponent ≥ 0 then ⟨mantissa * 2 ^ exponent.toNat, 1⟩
  else ⟨mantissa, 2 ^ (-exponent).toNat⟩

def decimalRatio (coefficient : Nat) (exponent : Int) : Ratio :=
  if exponent ≥ 0 then ⟨coefficient * 10 ^ exponent.toNat, 1⟩
  else ⟨coefficient, 10 ^ (-exponent).toNat⟩

def less (a b : Ratio) : Bool :=
  a.numerator * b.denominator < b.numerator * a.denominator

def lessEqual (a b : Ratio) : Bool :=
  a.numerator * b.denominator ≤ b.numerator * a.denominator

def decimalExponent (value : Ratio) : Int :=
  let estimate := (toString value.numerator).length - (toString value.denominator).length
  let estimate : Int := if value.numerator < value.denominator then
    -Int.ofNat ((toString value.denominator).length - (toString value.numerator).length)
    else Int.ofNat estimate
  if less value (decimalRatio 1 estimate) then estimate - 1 else estimate

/-- Adjacent decimal coefficients bracketing the value, nearest first and
even first on a tie. -/
def coefficientCandidates (value : Ratio) (exponent : Int) : Nat × Nat :=
  let scaled := if exponent ≥ 0 then
    { value with denominator := value.denominator * 10 ^ exponent.toNat }
    else { value with numerator := value.numerator * 10 ^ (-exponent).toNat }
  let quotient := scaled.numerator / scaled.denominator
  let remainder := scaled.numerator % scaled.denominator
  if 2 * remainder < scaled.denominator ||
      (2 * remainder == scaled.denominator && quotient % 2 == 0) then
    (quotient, quotient + 1)
  else (quotient + 1, quotient)

def roundedCoefficient (value : Ratio) (exponent : Int) : Nat :=
  (coefficientCandidates value exponent).1

def zeroes (count : Nat) : String := String.ofList (List.replicate count '0')

def renderDecimal (fixed : Bool) (coefficient : Nat) (exponent : Int) : String :=
  let original := (toString coefficient).toList
  let digits := (original.reverse.dropWhile (· == '0')).reverse
  let digits := if digits.isEmpty then ['0'] else digits
  let exponent := exponent + Int.ofNat (original.length - digits.length)
  let scientificExponent := exponent + Int.ofNat digits.length - 1
  if !fixed && (scientificExponent < -4 || scientificExponent ≥ 6) then
    let leading := String.ofList (digits.take 1)
    let trailing := if digits.length > 1 then "." ++ String.ofList (digits.drop 1) else ""
    let magnitude := toString scientificExponent.natAbs
    let magnitude := if magnitude.length < 2 then "0" ++ magnitude else magnitude
    leading ++ trailing ++ "e" ++ (if scientificExponent < 0 then "-" else "+") ++ magnitude
  else if exponent ≥ 0 then String.ofList digits ++ zeroes exponent.toNat
  else
    let point := Int.ofNat digits.length + exponent
    if point > 0 then
      String.ofList (digits.take point.toNat) ++ "." ++ String.ofList (digits.drop point.toNat)
    else "0." ++ zeroes (-point).toNat ++ String.ofList digits

def render (coefficient : Nat) (exponent : Int) := renderDecimal false coefficient exponent

def shortest (render : Nat → Int → String) (raw significandWidth exponentWidth : Nat) : String :=
  let negative := raw / 2 ^ (significandWidth + exponentWidth) != 0
  let encodedExponent := raw / 2 ^ significandWidth % 2 ^ exponentWidth
  let fraction := raw % 2 ^ significandWidth
  let signText := if negative then "-" else ""
  if encodedExponent = 2 ^ exponentWidth - 1 then
    if fraction != 0 then "NaN" else if negative then "-Inf" else "+Inf"
  else if encodedExponent = 0 && fraction = 0 then signText ++ "0"
  else
    let mantissa := if encodedExponent = 0 then fraction else fraction + 2 ^ significandWidth
    let bias := 2 ^ (exponentWidth - 1) - 1
    let exponent : Int := Int.ofNat (max encodedExponent 1) - Int.ofNat (bias + significandWidth)
    let value := binaryRatio mantissa exponent
    -- At a normal power of two above the smallest normal, the predecessor
    -- is half as far away as the successor. Include midpoint ties only for
    -- an even binary significand.
    let lower := if fraction = 0 && encodedExponent > 1 then
      binaryRatio (4 * mantissa - 1) (exponent - 2)
      else binaryRatio (2 * mantissa - 1) (exponent - 1)
    let upper := binaryRatio (2 * mantissa + 1) (exponent - 1)
    let inclusive := mantissa % 2 = 0
    let magnitude := decimalExponent value
    let result := (List.range 17).findSome? fun offset =>
      let decimalPower := magnitude - Int.ofNat offset
      -- The farther decimal can be the only one in the asymmetric interval.
      -- If neither bracketing point works, no other point at this scale can.
      let (nearest, other) := coefficientCandidates value decimalPower
      [nearest, other].findSome? fun coefficient =>
        let candidate := decimalRatio coefficient decimalPower
        let inside := if inclusive then lessEqual lower candidate && lessEqual candidate upper
          else less lower candidate && less candidate upper
        if inside then some (render coefficient decimalPower) else none
    match result with
    | some formatted => signText ++ formatted
    | none =>
      let exact := if exponent ≥ 0 then render (mantissa * 2 ^ exponent.toNat) 0
        else render (mantissa * 5 ^ (-exponent).toNat) exponent
      signText ++ exact

/-- Shortest round-tripping decimal, with the general-format exponent rule. -/
def formatIEEE (raw significandWidth exponentWidth : Nat) := shortest render raw significandWidth exponentWidth

def formatBits (bits : UInt64) : String := formatIEEE bits.toNat 52 11

/-- CEL-Go prints duration seconds without an exponent. -/
def formatFixed (f : Float) : String := shortest (renderDecimal true) f.toBits.toNat 52 11

/-- Descriptor diagnostics retain the original width. CEL promotes to double. -/
def formatBits32 (bits : UInt32) : String := formatIEEE bits.toNat 23 8

def formatFloat (value : Float) : String := formatBits value.toBits

end Cel.Decimal
