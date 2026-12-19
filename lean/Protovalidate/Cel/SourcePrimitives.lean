module

public import Protovalidate.Cel.SourceValue
public import Protovalidate.Cel.Integer
public import Protovalidate.Cel.TimeMeaning
public import Protovalidate.Cel.Numeric

@[expose] public section

namespace Cel.Source

def toExcept (value : Option α) (fault : Fault) : Except Fault α :=
  match value with
  | some value => .ok value
  | none => .error fault

inductive Primitive where
  | add | sub | mul | div | mod | neg
  | equal | less | lessEqual | greater | greaterEqual
  | size | contains | startsWith | endsWith | matches
  | toInt | toUInt | toDouble | toBool | toString | toBytes
  | timestamp | duration | isNan | isInf | isInfSign
  | isEmail | isHostname | isUri | isUriRef | isIp | isIpPrefix | isHostAndPort | unique
  deriving Repr, DecidableEq

namespace Primitives

/-- External scalar facilities. Each field has one typed operation; source
dispatch, arithmetic guards, collection traversal and rule meaning remain
defined here. Descriptor lookup expands absent recursive message defaults
only when a field is observed. -/
structure Native where
  doubleAdd : UInt64 → UInt64 → UInt64
  doubleSub : UInt64 → UInt64 → UInt64
  doubleMul : UInt64 → UInt64 → UInt64
  doubleDiv : UInt64 → UInt64 → UInt64
  doubleFromInt : Int → UInt64
  doubleFromNat : Nat → UInt64
  doubleParse : String → Option UInt64
  doubleFormat : UInt64 → String
  compileRegex : String → Option (String → Bool)
  email : String → Bool
  hostname : String → Bool
  uri : String → Bool
  uriReference : String → Bool
  ip : String → Int → Bool
  ipPrefix : String → Int → Bool → Bool
  hostAndPort : String → Bool → Bool
  timestampParse : String → Option Int
  durationParse : String → Option Int
  timestampFormat : Int → String
  durationFormat : Int → String
  defaultField : String → String → Option (Bool × Value)
  now : Int
  deriving Inhabited

/-- A schema pattern requires a successful compilation and a match. CEL
itself reports compilation failure as an error, including under negation. -/
def Native.regex (native : Native) (pattern value : String) : Bool :=
  (native.compileRegex pattern).any (· value)

/-- Exact IEEE-754 binary64 observations, with finite values represented as
integer ratios. Numeric overload selection determines operand promotion. -/
inductive Number where
  | finite (numerator : Int) (denominator : Nat)
  | negativeInfinity | positiveInfinity | nan
  deriving Repr, DecidableEq

def Number.ofNumeric : Cel.Numeric.Number → Number
  | .finite numerator denominator => .finite numerator denominator
  | .negativeInfinity => .negativeInfinity
  | .positiveInfinity => .positiveInfinity
  | .nan => .nan

def doubleNumber (bits : UInt64) : Number := Number.ofNumeric (Cel.Numeric.doubleNumber bits)

def number? : Value → Option Number
  | .signed value => some (.finite value 1)
  | .unsigned value => some (.finite value 1)
  | .double bits => some (doubleNumber bits)
  | _ => none

def numericValue? : Value → Option Cel.Numeric.Value
  | .signed value => some (.signed value)
  | .unsigned value => some (.unsigned value)
  | .double bits => some (.double bits)
  | _ => none

def comparisonNumbers? (a b : Value) : Option (Number × Number) := do
  let left ← numericValue? a
  let right ← numericValue? b
  let pair := Cel.Numeric.comparisonNumbers left right
  pure (Number.ofNumeric pair.1, Number.ofNumeric pair.2)

def Number.compare : Number → Number → Except Fault Ordering
  | .nan, _ | _, .nan => .error .invalidFormat
  | .negativeInfinity, .negativeInfinity | .positiveInfinity, .positiveInfinity => .ok .eq
  | .negativeInfinity, _ | _, .positiveInfinity => .ok .lt
  | .positiveInfinity, _ | _, .negativeInfinity => .ok .gt
  | .finite a ad, .finite b bd => .ok (Ord.compare (a * (bd : Int)) (b * (ad : Int)))

def Number.equal (a b : Number) : Bool :=
  match a.compare b with
  | .ok order => order == .eq
  | .error _ => false

def ordered (left right : Value) : Except Fault Ordering :=
  match comparisonNumbers? left right with
  | some (a, b) => a.compare b
  | none => match left, right with
    | .string a, .string b => .ok (compare a b)
    | .bytes a, .bytes b => .ok (compare a b)
    | .boolean a, .boolean b => .ok (compare a b)
    | .timestamp a, .timestamp b | .duration a, .duration b => .ok (compare a b)
    | _, _ => .error .typeMismatch

/-- A map comparison pairs each key with a unique counterpart. The
reverse traversal only checks that no two keys share a counterpart. -/
def mapMatches (a b : List (Value × Value))
    (keys values : Value → Value → Except Fault Bool) : Except Fault Bool :=
  a.allM fun x => do
    let outcomes ← b.mapM fun y => do
      if ← keys x.1 y.1 then return some (← values x.2 y.2)
      return none
    return outcomes.filterMap id == [true]

def equalAt (native : Native) : Nat → Value → Value → Except Fault Bool
  | 0, _, _ => .error .exhausted
  | fuel + 1, left, right =>
    match comparisonNumbers? left right with
    | some (a, b) => .ok (a.equal b)
    | none => match left, right with
      | .null, .null => .ok true
      | .boolean a, .boolean b => .ok (a == b)
      | .string a, .string b => .ok (a == b)
      | .bytes a, .bytes b => .ok (a == b)
      | .timestamp a, .timestamp b | .duration a, .duration b => .ok (a == b)
      | .list a, .list b => do
          if a.length != b.length then return false
          (a.zip b).allM fun (a, b) => equalAt native fuel a b
      | .map a, .map b => do
          if a.length != b.length then return false
          let cmp := equalAt native fuel
          let forward ← mapMatches a b cmp cmp
          let backward ← mapMatches b a (flip cmp) (fun _ _ => .ok true)
          return forward && backward
      | .object name a, .object other b => do
          if name != other || a.length != b.length then return false
          a.allM fun (field, present, value) =>
            match b.find? (fun entry => entry.1 == field) with
            | none => .ok false
            | some (_, otherPresent, otherValue) => do
                if present != otherPresent then return false
                equalAt native fuel value otherValue
      | .defaultObject name, .defaultObject other => .ok (name == other)
      | .object name fields, .defaultObject other
      | .defaultObject other, .object name fields => do
          if name != other then return false
          fields.allM fun (field, present, value) =>
            match native.defaultField name field with
            | none => .ok false
            | some (defaultPresent, defaultValue) => do
                if present != defaultPresent then return false
                equalAt native fuel value defaultValue
      | _, _ => .ok false

def depth : Value → Nat
  | .list values => 1 + (values.map depth).foldl max 0
  | .map entries => 1 + (entries.map fun entry => max (depth entry.1) (depth entry.2)).foldl max 0
  | .object _ fields => 1 + (fields.map fun field => depth field.2.2).foldl max 0
  | _ => 1
termination_by value => sizeOf value
decreasing_by
  all_goals
    have member := List.sizeOf_lt_of_mem ‹_ ∈ _›
    simp_all only [Value.list.sizeOf_spec, Value.map.sizeOf_spec, Value.object.sizeOf_spec]
  · omega
  · cases entry; simp_all; omega
  · cases entry; simp_all; omega
  · rcases field with ⟨name, present, value⟩; simp_all; omega

def equal (native : Native) (left right : Value) : Except Fault Bool :=
  equalAt native (depth left + depth right) left right

def signedResult (value : Option Int) (fault : Fault := .overflow) : Result :=
  toExcept (value.map Value.signed) fault

def unsignedResult (value : Option Nat) (fault : Fault := .overflow) : Result :=
  toExcept (value.map Value.unsigned) fault

def timeResult (ctor : Int → Value) (value : Option Int) : Result :=
  toExcept (value.map ctor) .overflow

def parseInt (text : String) : Option Int :=
  match text.toList with
  | '+' :: digits => (String.ofList digits).toNat?.map Int.ofNat
  | _ => text.toInt?

def intConversion : Value → Result
  | .signed value => signedResult (Cel.Semantics.Signed64.checked value)
  | .unsigned value => signedResult (Cel.Semantics.Signed64.checked value)
  | .string text => match parseInt text with
    | some value => signedResult (Cel.Semantics.Signed64.checked value)
    | none => .error .invalidFormat
  | .double bits => match doubleNumber bits with
    | .finite numerator denominator =>
        if -9223372036854775808 * (denominator : Int) < numerator ∧
            numerator < 9223372036854775808 * (denominator : Int) then
          .ok (.signed (numerator.tdiv denominator))
        else .error .overflow
    | _ => .error .overflow
  | _ => .error .typeMismatch

def uintConversion : Value → Result
  | .unsigned value => unsignedResult (Cel.Semantics.Unsigned64.checked value)
  | .signed value =>
      if 0 ≤ value then unsignedResult (Cel.Semantics.Unsigned64.checked value.toNat)
      else .error .overflow
  | .string text => match text.toNat? with
    | some value => unsignedResult (Cel.Semantics.Unsigned64.checked value)
    | none => .error .invalidFormat
  | .double bits => match doubleNumber bits with
    | .finite numerator denominator =>
        if 0 ≤ numerator ∧ numerator < 18446744073709551616 * (denominator : Int) then
          .ok (.unsigned (numerator.toNat / denominator))
        else .error .overflow
    | _ => .error .overflow
  | _ => .error .typeMismatch

def boolConversion : Value → Result
  | .boolean value => .ok (.boolean value)
  | .string text =>
      if text ∈ ["1", "t", "T", "true", "TRUE", "True"] then .ok (.boolean true)
      else if text ∈ ["0", "f", "F", "false", "FALSE", "False"] then .ok (.boolean false)
      else .error .invalidFormat
  | _ => .error .typeMismatch

def stringConversion (native : Native) : Value → Result
  | .string value => .ok (.string value)
  | .boolean value => .ok (.string (if value then "true" else "false"))
  | .signed value => .ok (.string (toString value))
  | .unsigned value => .ok (.string (toString value))
  | .double bits => .ok (.string (native.doubleFormat bits))
  | .bytes values => toExcept ((String.fromUTF8? ⟨values.toArray⟩).map Value.string) .invalidFormat
  | .timestamp value => .ok (.string (native.timestampFormat value))
  | .duration value => .ok (.string (native.durationFormat value))
  | _ => .error .typeMismatch

def listContains [BEq α] (haystack needle : List α) : Bool :=
  needle.length == 0 || (decide (needle.length ≤ haystack.length) &&
    (List.range (haystack.length - needle.length + 1)).any fun start =>
      (haystack.drop start).take needle.length == needle)

def contains (native : Native) : Value → Value → Result
  | .string value, .string pattern =>
      .ok (.boolean (pattern.isEmpty || (value.splitOn pattern).length != 1))
  | .bytes value, .bytes pattern => .ok (.boolean (listContains value pattern))
  | .list values, item => return .boolean (← values.anyM (equal native item))
  | _, _ => .error .typeMismatch

def unique (native : Native) : List Value → Except Fault Bool
  | [] => .ok true
  | value :: rest => do
      if ← rest.anyM (equal native value) then return false
      unique native rest

def apply (native : Native) : Primitive → List Value → Result
  | .add, [.signed a, .signed b] => signedResult (Cel.Semantics.Signed64.add a b)
  | .sub, [.signed a, .signed b] => signedResult (Cel.Semantics.Signed64.sub a b)
  | .mul, [.signed a, .signed b] => signedResult (Cel.Semantics.Signed64.mul a b)
  | .div, [.signed a, .signed b] =>
      signedResult (Cel.Semantics.Signed64.div a b) (if b = 0 then .divisionByZero else .overflow)
  | .mod, [.signed a, .signed b] =>
      signedResult (Cel.Semantics.Signed64.mod a b) (if b = 0 then .divisionByZero else .overflow)
  | .neg, [.signed a] => signedResult (Cel.Semantics.Signed64.neg a)
  | .add, [.unsigned a, .unsigned b] => unsignedResult (Cel.Semantics.Unsigned64.add a b)
  | .sub, [.unsigned a, .unsigned b] => unsignedResult (Cel.Semantics.Unsigned64.sub a b)
  | .mul, [.unsigned a, .unsigned b] => unsignedResult (Cel.Semantics.Unsigned64.mul a b)
  | .div, [.unsigned a, .unsigned b] =>
      unsignedResult (Cel.Semantics.Unsigned64.div a b) .divisionByZero
  | .mod, [.unsigned a, .unsigned b] =>
      unsignedResult (Cel.Semantics.Unsigned64.mod a b) .divisionByZero
  | .add, [.double a, .double b] => .ok (.double (native.doubleAdd a b))
  | .sub, [.double a, .double b] => .ok (.double (native.doubleSub a b))
  | .mul, [.double a, .double b] => .ok (.double (native.doubleMul a b))
  | .div, [.double a, .double b] => .ok (.double (native.doubleDiv a b))
  | .neg, [.double bits] => .ok (.double (negateDouble bits))
  | .add, [.string a, .string b] => .ok (.string (a ++ b))
  | .add, [.bytes a, .bytes b] => .ok (.bytes (a ++ b))
  | .add, [.list a, .list b] => .ok (.list (a ++ b))
  | .add, [.timestamp t, .duration d] | .add, [.duration d, .timestamp t] =>
      timeResult .timestamp (Cel.Semantics.Time.timestampAddDuration t d)
  | .sub, [.timestamp t, .duration d] =>
      timeResult .timestamp (Cel.Semantics.Time.timestampSubDuration t d)
  | .sub, [.timestamp a, .timestamp b] =>
      timeResult .duration (Cel.Semantics.Time.timestampDifference a b)
  | .add, [.duration a, .duration b] => timeResult .duration (Cel.Semantics.Time.durationAdd a b)
  | .sub, [.duration a, .duration b] => timeResult .duration (Cel.Semantics.Time.durationSub a b)
  | .neg, [.duration value] => timeResult .duration (Cel.Semantics.Time.durationNeg value)
  | .equal, [a, b] => return .boolean (← equal native a b)
  | .less, [a, b] => return .boolean ((← ordered a b) == .lt)
  | .lessEqual, [a, b] => return .boolean ((← ordered a b) != .gt)
  | .greater, [a, b] => return .boolean ((← ordered a b) == .gt)
  | .greaterEqual, [a, b] => return .boolean ((← ordered a b) != .lt)
  | .size, [.string value] => signedResult (Cel.Semantics.Signed64.checked value.length)
  | .size, [.bytes value] => signedResult (Cel.Semantics.Signed64.checked value.length)
  | .size, [.list value] => signedResult (Cel.Semantics.Signed64.checked value.length)
  | .size, [.map value] => signedResult (Cel.Semantics.Signed64.checked value.length)
  | .contains, [value, pattern] => contains native value pattern
  | .startsWith, [.string value, .string pattern] => .ok (.boolean (value.startsWith pattern))
  | .endsWith, [.string value, .string pattern] => .ok (.boolean (value.endsWith pattern))
  | .startsWith, [.bytes value, .bytes pattern] =>
      .ok (.boolean (value.take pattern.length == pattern && pattern.length ≤ value.length))
  | .endsWith, [.bytes value, .bytes pattern] =>
      .ok (.boolean (value.drop (value.length - pattern.length) == pattern && pattern.length ≤ value.length))
  | .matches, [.string value, .string pattern] =>
      toExcept ((native.compileRegex pattern).map fun test => .boolean (test value)) .invalidFormat
  | .toInt, [value] => intConversion value
  | .toUInt, [value] => uintConversion value
  | .toBool, [value] => boolConversion value
  | .toString, [value] => stringConversion native value
  | .toDouble, [.double bits] => .ok (.double bits)
  | .toDouble, [.signed value] => .ok (.double (native.doubleFromInt value))
  | .toDouble, [.unsigned value] => .ok (.double (native.doubleFromNat value))
  | .toDouble, [.string value] => toExcept ((native.doubleParse value).map (Value.double ∘ canonicalDouble)) .invalidFormat
  | .toBytes, [.bytes value] => .ok (.bytes value)
  | .toBytes, [.string value] => .ok (.bytes value.toUTF8.toList)
  | .timestamp, [.string text] => toExcept ((native.timestampParse text).map Value.timestamp) .invalidFormat
  | .timestamp, [.timestamp value] => .ok (.timestamp value)
  | .duration, [.string text] => toExcept ((native.durationParse text).map Value.duration) .invalidFormat
  | .duration, [.duration value] => .ok (.duration value)
  | .isNan, [.double bits] => .ok (.boolean (doubleNumber bits == .nan))
  | .isInf, [.double bits] =>
      .ok (.boolean (doubleNumber bits == .positiveInfinity || doubleNumber bits == .negativeInfinity))
  | .isInf, [.double bits, .signed sign] | .isInfSign, [.double bits, .signed sign] =>
      .ok (.boolean ((sign ≥ 0 && doubleNumber bits == .positiveInfinity) ||
        (sign ≤ 0 && doubleNumber bits == .negativeInfinity)))
  | .isEmail, [.string value] => .ok (.boolean (native.email value))
  | .isHostname, [.string value] => .ok (.boolean (native.hostname value))
  | .isUri, [.string value] => .ok (.boolean (native.uri value))
  | .isUriRef, [.string value] => .ok (.boolean (native.uriReference value))
  | .isIp, [.string value] => .ok (.boolean (native.ip value 0))
  | .isIp, [.string value, .signed version] => .ok (.boolean (native.ip value version))
  | .isIpPrefix, [.string value] => .ok (.boolean (native.ipPrefix value 0 false))
  | .isIpPrefix, [.string value, .boolean strict] => .ok (.boolean (native.ipPrefix value 0 strict))
  | .isIpPrefix, [.string value, .signed version] => .ok (.boolean (native.ipPrefix value version false))
  | .isIpPrefix, [.string value, .signed version, .boolean strict] =>
      .ok (.boolean (native.ipPrefix value version strict))
  | .isHostAndPort, [.string value, .boolean required] => .ok (.boolean (native.hostAndPort value required))
  | .unique, [.list values] => return .boolean (← unique native values)
  | _, _ => .error .typeMismatch

end Primitives
end Cel.Source
