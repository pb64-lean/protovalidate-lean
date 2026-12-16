module

public import Protovalidate.Cel.SourceValue

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source

/-- Original protobuf field kind, retained separately from its CEL scalarization. -/
inductive Kind where
  | double | float | int64 | uint64 | int32 | fixed64 | fixed32 | bool | string
  | message (name : String) | bytes | uint32 | enumeration (name : String)
  | sfixed32 | sfixed64 | sint32 | sint64
  deriving Repr, DecidableEq

inductive Cardinality where
  | singular | repeated | map (key value : Kind)
  deriving Repr, DecidableEq

inductive Ignore where
  | unspecified | ifZeroValue | always
  deriving Repr, DecidableEq

/-- A serialized source descriptor, not a description inferred from a lowered
predicate. The observation boundary must preserve all these fields. -/
structure Field where
  number : Nat
  name : String
  kind : Kind
  cardinality : Cardinality := .singular
  hasPresence : Bool := false
  oneof : Option String := none
  required : Bool := false
  ignore : Ignore := .unspecified
  ignoreSpecified : Bool := false
  deriving Repr, DecidableEq

/-- Message-oneof membership changes the default ignore policy, but never an
explicit field-level ignore annotation. -/
def Field.inMessageOneof (field : Field) (members : List String) : Field :=
  if field.name ∈ members ∧ field.ignoreSpecified = false then
    { field with ignore := .ifZeroValue }
  else field

/-- Required is tested before ignore-zero. An active protobuf-oneof member
already has presence; its own required annotation adds no constraint. -/
def Field.Accepts (field : Field) (present : Bool) (body : Prop) : Prop :=
  if field.ignore = .always then True
  else (field.required = true → field.oneof = none → present = true) ∧
    (if field.hasPresence || field.ignore == .ifZeroValue then present = true → body else body)

/-- Zero for validation of implicit fields and collection items. Both IEEE
signed zeros are zero. A present message is never skipped by this test. -/
def IsZero : Value → Prop
  | .boolean value => value = false
  | .signed value => value = 0
  | .unsigned value => value = 0
  | .double bits => bits.toNat % 9223372036854775808 = 0
  | .string value => value = ""
  | .bytes value => value = []
  | .list value => value = []
  | .map value => value = []
  | .object _ _ => False
  | .defaultObject _ => True
  | .timestamp _ | .duration _ => False
  | .null => True

instance (value : Value) : Decidable (IsZero value) := by
  cases value <;> simp only [IsZero] <;> infer_instance

/-- The numeric zero test used by required and ignore-zero can differ from
the presence bit observed by CEL. In particular, protobuf has(-0.0) is true. -/
def nonzero (value : Value) : Bool := !decide (IsZero value)

theorem IsZero.message_false (name : String) (fields : List (String × Bool × Value)) :
    ¬IsZero (.object name fields) := not_false

theorem IsZero.timestamp_false (value : Int) : ¬IsZero (.timestamp value) := not_false

theorem IsZero.duration_false (value : Int) : ¬IsZero (.duration value) := not_false

/-- Structural schema composition. Atoms are interpreted by the independent
standard-rule and original-CEL semantics. Repeated and map nodes validate
each observed value, including messages with their own constraints. -/
inductive Rules (Atom : Type) where
  | pass
  | atom (annotation : Atom)
  | and (left right : Rules Atom)
  | field (descriptor : Field) (body : Rules Atom)
  | implicitField (descriptor : Field) (body : Rules Atom)
  | each (body : Rules Atom)
  | keys (body : Rules Atom)
  | values (body : Rules Atom)
  | item (ignore : Ignore) (required : Bool) (body : Rules Atom)
  | oneof (names : List String) (required : Bool)
  | message (typeName : String) (body : Rules Atom)

def Rules.Accepts (meaning : Atom → Value → Prop) : Rules Atom → Value → Prop
  | .pass, _ => True
  | .atom annotation, value => meaning annotation value
  | .and left right, value => left.Accepts meaning value ∧ right.Accepts meaning value
  | .field descriptor body, value =>
      match value.field? descriptor.name with
      | none => False
      | some (present, contents) => descriptor.Accepts present (body.Accepts meaning contents)
  | .implicitField descriptor body, value =>
      match value.field? descriptor.name with
      | none => False
      | some (_, contents) => descriptor.Accepts (nonzero contents) (body.Accepts meaning contents)
  | .each body, .list observed => ∀ value ∈ observed, body.Accepts meaning value
  | .keys body, .map entries => ∀ entry ∈ entries, body.Accepts meaning entry.1
  | .values body, .map entries => ∀ entry ∈ entries, body.Accepts meaning entry.2
  | .item ignore _ body, value =>
      if ignore = .always then True
      else if ignore = .ifZeroValue then IsZero value ∨ body.Accepts meaning value
      else body.Accepts meaning value
  | .oneof names required, value =>
      (∀ name ∈ names, ∃ present contents, value.field? name = some (present, contents)) ∧
      let active := names.filter (fun name => (value.field? name).any (·.1))
      active.length ≤ 1 ∧ (required = true → active.length = 1)
  | .message name body, value@(.object actual _) => actual = name ∧ body.Accepts meaning value
  | _, _ => False

theorem Field.accepts_ignore_always (field : Field) (present : Bool) (body : Prop)
    (ignored : field.ignore = .always) : field.Accepts present body := by
  simp [Field.Accepts, ignored]

theorem Field.accepts_required_presence (field : Field) (present : Bool) (body : Prop)
    (active : field.ignore ≠ .always) (required : field.required = true)
    (notMember : field.oneof = none) (accepted : field.Accepts present body) : present = true := by
  have parts : (field.required = true → field.oneof = none → present = true) ∧
      (if field.hasPresence || field.ignore == .ifZeroValue then present = true → body else body) := by
    simpa [Field.Accepts, active] using accepted
  exact parts.1 required notMember

theorem Field.accepts_present_iff (field : Field) (body : Prop)
    (active : field.ignore ≠ .always) : field.Accepts true body ↔ body := by
  simp [Field.Accepts, active]

theorem Field.accepts_absent_optional (field : Field) (body : Prop)
    (optional : field.required = false) (presence : field.hasPresence = true) :
    field.Accepts false body := by
  simp [Field.Accepts, optional, presence]

theorem Field.accepts_congr (field : Field) (present : Bool) {left right : Prop}
    (equivalent : left ↔ right) : field.Accepts present left ↔ field.Accepts present right := by
  simp only [Field.Accepts, equivalent]

/-- Composition changes only the atom interpretation; it cannot omit a field,
skip an element, change presence, or move the required/ignore guard. -/
theorem Rules.accepts_congr (left right : Atom → Value → Prop)
    (atoms : ∀ annotation value, left annotation value ↔ right annotation value)
    (rules : Rules Atom) (value : Value) :
    rules.Accepts left value ↔ rules.Accepts right value := by
  induction rules generalizing value with
  | pass => rfl
  | atom annotation => exact atoms annotation value
  | and a b ia ib => simp only [Accepts, ia, ib]
  | field descriptor body ih =>
      simp only [Accepts]
      cases value.field? descriptor.name with
      | none => rfl
      | some slot => exact Field.accepts_congr descriptor slot.1 (ih slot.2)
  | implicitField descriptor body ih =>
      simp only [Accepts]
      cases value.field? descriptor.name with
      | none => rfl
      | some slot => exact Field.accepts_congr descriptor (nonzero slot.2) (ih slot.2)
  | each body ih => cases value <;> simp only [Accepts, ih]
  | keys body ih => cases value <;> simp only [Accepts, ih]
  | values body ih => cases value <;> simp only [Accepts, ih]
  | item ignore required body ih => simp only [Accepts, ih]
  | oneof names required => rfl
  | message name body ih => cases value <;> simp only [Accepts, ih]

end Protovalidate.Schema
