module

public import Protovalidate.Cel.Decimal

@[expose] public section

namespace Cel.Decimal

/-- Round an exact positive ratio to the binary64 lattice. Subnormals share
the spacing of the smallest normal. A rounded carry into the next binade
increments the exponent directly in the packed bits. -/
def roundedBits? (value : Ratio) : Option Nat := do
  if value.numerator == 0 then return 0
  let estimate := (value.numerator.log2 : Int) - value.denominator.log2
  let exponent := if less value (binaryRatio 1 estimate) then estimate - 1 else estimate
  guard (exponent < 1024)
  let unit := max (-1074) (exponent - 52)
  let scale := binaryRatio 1 (-unit)
  let mantissa := roundedCoefficient
    ⟨value.numerator * scale.numerator, value.denominator * scale.denominator⟩ 0
  let payload := (unit + 1074).toNat * 2 ^ 52 + mantissa
  guard (payload < 2047 * 2 ^ 52)
  return payload

def takeSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | cs => (false, cs)

/-- A separator may occur between digits or immediately after 0x. -/
def digits? (cs : List Char) (hex : Bool) (afterPrefix := false) : Option (List Nat) := do
  let mut previous := afterPrefix
  let mut digits := []
  for c in cs do
    if c == '_' then
      guard previous
      previous := false
    else
      guard (c.isDigit || (hex && c.isHexDigit))
      let digit := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
      digits := digit :: digits
      previous := true
  guard (previous || cs.isEmpty)
  return digits.reverse

/-- For more than 800 significant digits before the decimal point, Go 1.25's
strconv decimal fallback caps the point position at 800, unlike its fast
path. Reproduce the latter's Eisel-Lemire decision on the first 19 digits.
The normalized powers are computed exactly in place of a 128-bit table. -/
def fastDecimalBits? (m : Nat) (power : Int) : Option Nat := do
  guard (-348 ≤ power && power ≤ 347)
  let exponent := (217706 * power) / 65536
  let factor := decimalRatio 1 power
  let scale := binaryRatio 1 (127 - exponent)
  let multiplier := (factor.numerator * scale.numerator) / (factor.denominator * scale.denominator)
  let n := m * 2 ^ (63 - m.log2)
  -- Retain the top 55 bits. If the low 73 bits could carry into them,
  -- widen the product to 192 bits and check the remaining 137 bits.
  let product := n * (multiplier / 2 ^ 64)
  let product ← if product % 2 ^ 73 + n ≥ 2 ^ 73 then do
    let wide := n * multiplier
    guard (wide % 2 ^ 137 + n < 2 ^ 137)
    pure (wide / 2 ^ 64)
  else some product
  let top : Nat := product / 2 ^ 127
  let significand : Nat := product / 2 ^ (73 + top)
  guard (!(product % 2 ^ 73 == 0 && significand % 4 == 1))
  let bits := (exponent + m.log2 + top + 1022) * 2 ^ 52 + ((significand + 1) / 2 : Nat)
  guard (2 ^ 52 ≤ bits && bits < 2047 * 2 ^ 52)
  return bits.toNat

/-- Go's fallback keeps 800 decimal digits, enough to represent every
binary64 midpoint. A sticky digit distinguishes a tie from rounding up. -/
def mantissaBits? (digits : List Nat) (fracDigits : Nat) (exponent : Int)
    (hex : Bool) : Option Nat := do
  let digits := digits.dropWhile (· == 0)
  if digits.isEmpty then return 0
  let excess := if hex then 0 else digits.length - fracDigits - 800
  if excess > 0 then
    let m := (digits.take 19).foldl (fun n d => 10 * n + d) 0
    let power := exponent + digits.length - fracDigits - 19
    if let some bits := fastDecimalBits? m power then
      if (digits.drop 19).all (· == 0) || fastDecimalBits? (m + 1) power == some bits then
        return bits
  let base := if hex then 16 else 10
  let limit := if hex then 16 else 800
  let n := (digits.take limit).foldl (fun n d => base * n + d) 0
  let tail := digits.drop limit
  let sticky := tail.any (· != 0)
  let n := if sticky then base * n + 1 else n
  let shift := (tail.length : Int) - fracDigits - excess - (if sticky then 1 else 0)
  let power := exponent + (if hex then 4 else 1) * shift
  if power < -(n.log2 : Int) - 1075 then return 0
  guard (power < 1024)
  roundedBits? (if hex then binaryRatio n power else decimalRatio n power)

/-- CEL-Go uses strconv.ParseFloat with a 64-bit result. Accept decimal
and hexadecimal syntax, including exponents and separators. An explicit
infinity is valid, whereas overflow of a finite literal is a parse error. -/
def parseBits? (text : String) : Option UInt64 := do
  let cs := text.toList.map Char.toLower
  if cs == ['n', 'a', 'n'] then return 0x7ff8000000000000
  let (negative, body) := takeSign cs
  let sign := if negative then 2 ^ 63 else 0
  if body == ['i', 'n', 'f'] || body == "infinity".toList then
    return UInt64.ofNat (sign + 2047 * 2 ^ 52)
  let hex := body.take 2 == ['0', 'x']
  let body := if hex then body.drop 2 else body
  let (mantissa, rest) := body.span (· != if hex then 'p' else 'e')
  let exponent ← match rest with
    | [] => if hex then none else some (0 : Int)
    | _ :: e => do
      let (neg, e) := takeSign e
      let digits ← digits? e false
      guard (!digits.isEmpty)
      -- strconv.readFloat stops accumulating the exponent once it reaches 10000.
      let n : Nat := digits.foldl (fun n d => if n < 10000 then n * 10 + d else n) 0
      pure (if neg then -(n : Int) else n)
  let (whole, fraction) := mantissa.span (· != '.')
  let whole ← digits? whole hex hex
  let fraction ← digits? fraction.tail hex
  guard (!whole.isEmpty || !fraction.isEmpty)
  let payload ← mantissaBits? (whole ++ fraction) fraction.length exponent hex
  return UInt64.ofNat (sign + payload)

end Cel.Decimal
