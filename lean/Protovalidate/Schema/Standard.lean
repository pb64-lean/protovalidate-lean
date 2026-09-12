module

public import Protovalidate.Cel.SourceValue
public import Protovalidate.Schema.Numeric

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source

structure LengthRules where
  exact : Option Nat := none
  minimum : Option Nat := none
  maximum : Option Nat := none
  deriving Repr

def LengthRules.Accepts (rules : LengthRules) (length : Nat) : Prop :=
  (rules.exact ≠ none ∨ rules.minimum ≠ none ∨ rules.maximum ≠ none → length < 9223372036854775808) ∧
  (∀ n, rules.exact = some n → length = n) ∧
  (∀ n, rules.minimum = some n → n ≤ length) ∧
  (∀ n, rules.maximum = some n → length ≤ n)

inductive TextFormat where
  | email | hostname | ip | ipv4 | ipv6 | uri | uriReference | address | uuid | trimmedUuid
  | ipWithPrefix | ipv4WithPrefix | ipv6WithPrefix | ipPrefix | ipv4Prefix | ipv6Prefix | hostAndPort
  deriving Repr, DecidableEq

structure StringRules where
  constant : Option String := none
  characters : LengthRules := {}
  bytes : LengthRules := {}
  pattern : Option String := none
  startsWith : Option String := none
  endsWith : Option String := none
  contains : Option String := none
  notContains : Option String := none
  inside : List String := []
  outside : List String := []
  format : Option TextFormat := none
  deriving Repr

structure BytesRules where
  constant : Option (List UInt8) := none
  length : LengthRules := {}
  startsWith : Option (List UInt8) := none
  endsWith : Option (List UInt8) := none
  contains : Option (List UInt8) := none
  inside : List (List UInt8) := []
  outside : List (List UInt8) := []
  deriving Repr

structure EnumRules where
  constant : Option Int := none
  definedOnly : Bool := false
  declaredNumbers : List Int
  inside : List Int := []
  outside : List Int := []
  deriving Repr

/-- Named primitive interpretations only: IEEE comparisons, string/byte
recognizers, and CEL scalar equality. These do not interpret annotations,
presence, containers, schema structure, or a complete validation operation. -/
structure Primitives where
  doubleOrder : NumericOrder UInt64
  doubleFinite : UInt64 → Bool
  stringPrefix : String → String → Bool
  stringSuffix : String → String → Bool
  stringContains : String → String → Bool
  regex : String → String → Bool
  format : TextFormat → String → Bool
  bytesPrefix : List UInt8 → List UInt8 → Bool
  bytesSuffix : List UInt8 → List UInt8 → Bool
  bytesContains : List UInt8 → List UInt8 → Bool
  equal : Value → Value → Except Fault Bool

def StringRules.Accepts (primitives : Primitives) (rules : StringRules) (value : String) : Prop :=
  (∀ constant, rules.constant = some constant → value = constant) ∧
  rules.characters.Accepts value.length ∧ rules.bytes.Accepts value.utf8ByteSize ∧
  (∀ pattern, rules.pattern = some pattern → primitives.regex pattern value = true) ∧
  (∀ text, rules.startsWith = some text → primitives.stringPrefix value text = true) ∧
  (∀ text, rules.endsWith = some text → primitives.stringSuffix value text = true) ∧
  (∀ text, rules.contains = some text → primitives.stringContains value text = true) ∧
  (∀ text, rules.notContains = some text → primitives.stringContains value text = false) ∧
  (rules.inside = [] ∨ value ∈ rules.inside) ∧ value ∉ rules.outside ∧
  (∀ format, rules.format = some format → primitives.format format value = true)

def BytesRules.Accepts (primitives : Primitives) (rules : BytesRules) (value : List UInt8) : Prop :=
  (∀ constant, rules.constant = some constant → value = constant) ∧
  rules.length.Accepts value.length ∧
  (∀ text, rules.startsWith = some text → primitives.bytesPrefix value text = true) ∧
  (∀ text, rules.endsWith = some text → primitives.bytesSuffix value text = true) ∧
  (∀ text, rules.contains = some text → primitives.bytesContains value text = true) ∧
  (rules.inside = [] ∨ value ∈ rules.inside) ∧ value ∉ rules.outside

def EnumRules.Accepts (rules : EnumRules) (value : Int) : Prop :=
  (∀ constant, rules.constant = some constant → value = constant) ∧
  (rules.definedOnly = true → value ∈ rules.declaredNumbers) ∧
  (rules.inside = [] ∨ value ∈ rules.inside) ∧ value ∉ rules.outside

/-- Original scalar and container annotations. Required, ignore, CEL rules,
and recursive element constraints are separate structural nodes. -/
inductive Standard where
  | signed (rules : NumericRules Int)
  | unsigned (rules : NumericRules Nat)
  | double (rules : NumericRules UInt64) (finite : Bool)
  | boolean (constant : Option Bool)
  | string (rules : StringRules)
  | bytes (rules : BytesRules)
  | enumeration (rules : EnumRules)
  | timestamp (rules : NumericRules Int)
  | duration (rules : NumericRules Int)
  | repeated (length : LengthRules) (unique : Bool)
  | map (length : LengthRules)
  deriving Repr

def Standard.Accepts (primitives : Primitives) : Standard → Value → Prop
  | .signed rules, .signed value => rules.Accepts NumericOrder.int value
  | .unsigned rules, .unsigned value => rules.Accepts NumericOrder.nat value
  | .double rules finite, .double bits =>
      rules.Accepts primitives.doubleOrder bits ∧ (finite = true → primitives.doubleFinite bits = true)
  | .boolean constant, .boolean value => ∀ expected, constant = some expected → value = expected
  | .string rules, .string value => rules.Accepts primitives value
  | .bytes rules, .bytes value => rules.Accepts primitives value
  | .enumeration rules, .signed value => rules.Accepts value
  | .timestamp rules, .timestamp value => rules.Accepts NumericOrder.int value
  | .duration rules, .duration value => rules.Accepts NumericOrder.int value
  | .repeated length unique, .list values => length.Accepts values.length ∧
      (unique = true → values.Pairwise (fun a b => primitives.equal a b = .ok false))
  | .map length, .map entries => length.Accepts entries.length
  | _, _ => False

@[simp] theorem Standard.accepts_signed (primitives : Primitives) (rules : NumericRules Int) (value : Int) :
    (Standard.signed rules).Accepts primitives (.signed value) ↔ rules.Accepts NumericOrder.int value := Iff.rfl

@[simp] theorem Standard.accepts_unsigned (primitives : Primitives) (rules : NumericRules Nat) (value : Nat) :
    (Standard.unsigned rules).Accepts primitives (.unsigned value) ↔ rules.Accepts NumericOrder.nat value := Iff.rfl

@[simp] theorem Standard.accepts_timestamp (primitives : Primitives) (rules : NumericRules Int) (value : Int) :
    (Standard.timestamp rules).Accepts primitives (.timestamp value) ↔ rules.Accepts NumericOrder.int value := Iff.rfl

@[simp] theorem Standard.accepts_duration (primitives : Primitives) (rules : NumericRules Int) (value : Int) :
    (Standard.duration rules).Accepts primitives (.duration value) ↔ rules.Accepts NumericOrder.int value := Iff.rfl

@[simp] theorem Standard.accepts_boolean (primitives : Primitives) (constant : Option Bool) (value : Bool) :
    (Standard.boolean constant).Accepts primitives (.boolean value) ↔
      ∀ expected, constant = some expected → value = expected := Iff.rfl

@[simp] theorem Standard.accepts_string (primitives : Primitives) (rules : StringRules) (value : String) :
    (Standard.string rules).Accepts primitives (.string value) ↔ rules.Accepts primitives value := Iff.rfl

@[simp] theorem Standard.accepts_enumeration (primitives : Primitives) (rules : EnumRules) (value : Int) :
    (Standard.enumeration rules).Accepts primitives (.signed value) ↔ rules.Accepts value := Iff.rfl

@[simp] theorem Standard.accepts_bytes (primitives : Primitives) (rules : BytesRules) (value : List UInt8) :
    (Standard.bytes rules).Accepts primitives (.bytes value) ↔ rules.Accepts primitives value := Iff.rfl

@[simp] theorem Standard.accepts_repeated (primitives : Primitives) (length : LengthRules)
    (unique : Bool) (values : List Value) :
    (Standard.repeated length unique).Accepts primitives (.list values) ↔
      length.Accepts values.length ∧
        (unique = true → values.Pairwise (fun a b => primitives.equal a b = .ok false)) := Iff.rfl

@[simp] theorem Standard.accepts_map (primitives : Primitives) (length : LengthRules)
    (values : List (Value × Value)) :
    (Standard.map length).Accepts primitives (.map values) ↔ length.Accepts values.length := Iff.rfl

@[simp] theorem Standard.accepts_double (primitives : Primitives) (rules : NumericRules UInt64)
    (finite : Bool) (value : UInt64) :
    (Standard.double rules finite).Accepts primitives (.double value) ↔
      rules.Accepts primitives.doubleOrder value ∧ (finite = true → primitives.doubleFinite value = true) := Iff.rfl

end Protovalidate.Schema
