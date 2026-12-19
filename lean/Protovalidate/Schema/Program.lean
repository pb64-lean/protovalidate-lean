module

public import Protovalidate.Schema.Certificate
public import Protovalidate.Runtime

/-! An ordered, typed standard-rule program. The descriptor and the validator
share the same sequence of tests. Failure selects the first false test. -/

@[expose] public section
namespace Protovalidate.Schema

open Cel.Source

structure Test (α : Type) where
  key : String
  check : α → Bool
  emptyId : Bool := false

def Test.ruleId (t : Test α) (family : String) (empty := false) : String :=
  family ++ "." ++ t.key ++ (if empty && t.emptyId then "_empty" else "")

structure RuleId where
  id : String
  emptyId : Option String := none
  deriving BEq, Repr

def Test.ids (family : String) (t : Test α) : RuleId :=
  { id := t.ruleId family
    emptyId := if t.emptyId then some (t.ruleId family true) else none }

abbrev Program (α : Type) := List (Test α)

namespace Program

def valid (tests : Program α) (x : α) : Bool := tests.all (·.check x)

def first (tests : Program α) (x : α) : Option (Test α) :=
  tests.find? (fun t => !t.check x)

theorem first_none (tests : Program α) (x : α) :
    first tests x = none ↔ valid tests x = true := by
  simp [first, valid, List.find?_eq_none, List.all_eq_true]

def decision (tests : Program α) (x : α) (error : Test α → Violation) :
    Decision (valid tests x = true) :=
  match h : first tests x with
  | none => .ok ((first_none tests x).mp h)
  | some t => .fail (fun ok => by rw [(first_none tests x).mpr ok] at h; contradiction) (error t)

theorem first_failure (tests : Program α) (x : α) (error : Test α → Violation)
    (mk : valid tests x = true → β) (v : Violation) :
    (decision tests x error).toExcept mk = .error v ↔ (first tests x).map error = some v := by
  unfold decision
  split <;> simp [Decision.toExcept, *]

def optional (name : String) (param : Option β) (test : β → α → Bool) : Program α :=
  param.toList.map fun b => ⟨name, test b, false⟩

def enabled (name : String) (on : Bool) (test : α → Bool) : Program α :=
  if on then [⟨name, test, false⟩] else []

def choices (eq : α → α → Bool) (inside outside : List α) : Program α :=
  enabled "in" (!inside.isEmpty) (fun x => inside.any (eq x)) ++
  enabled "not_in" (!outside.isEmpty) (fun x => !(outside.any (eq x)))

def lengths (r : LengthRules) (measure : α → Nat) (key : String) (exact := "len") : Program α :=
  let test (f : Nat → Nat → Bool) (n : Nat) (x : α) :=
    let len := measure x
    decide (len < 2^63) && f len n
  optional exact r.exact (test (· == ·)) ++
  optional ("min_" ++ key) r.minimum (test (· ≥ ·)) ++
  optional ("max_" ++ key) r.maximum (test (· ≤ ·))

def range (order : NumericOrder α) (r : NumericRules α) : Program α :=
  let gt (l : NumericBound α) := if l.inclusive then "gte" else "gt"
  let lt (h : NumericBound α) := if h.inclusive then "lte" else "lt"
  let low (l : NumericBound α) (x : α) :=
    if l.inclusive then order.lessEqual l.value x else order.less l.value x
  let high (h : NumericBound α) (x : α) :=
    if h.inclusive then order.lessEqual x h.value else order.less x h.value
  match r.lower, r.upper with
  | none, none => []
  | some l, none => [⟨gt l, low l, false⟩]
  | none, some h => [⟨lt h, high h, false⟩]
  | some l, some h =>
    let inverted := order.less h.value l.value
    let key := gt l ++ "_" ++ lt h ++ (if inverted then "_exclusive" else "")
    [⟨key, fun x => if order.lessEqual l.value h.value then low l x && high h x
                    else inverted && (high h x || low l x), false⟩]

def numeric (order : NumericOrder α) (r : NumericRules α) : Program α :=
  optional "const" r.constant (fun v x => order.equal x v) ++
  range order r ++ choices order.equal r.inside r.outside

def formats : List (String × TextFormat) :=
  [("email",.email), ("hostname",.hostname), ("ip",.ip), ("ipv4",.ipv4), ("ipv6",.ipv6),
   ("uri",.uri), ("uri_ref",.uriReference), ("address",.address), ("uuid",.uuid),
   ("tuuid",.trimmedUuid), ("ip_with_prefixlen",.ipWithPrefix),
   ("ipv4_with_prefixlen",.ipv4WithPrefix), ("ipv6_with_prefixlen",.ipv6WithPrefix),
   ("ip_prefix",.ipPrefix), ("ipv4_prefix",.ipv4Prefix), ("ipv6_prefix",.ipv6Prefix),
   ("host_and_port",.hostAndPort)]

def formatKey (f : TextFormat) : String :=
  ((formats.find? (·.2 == f)).map Prod.fst).getD ""

def strings (p : Primitives) (r : StringRules) : Program String :=
  optional "const" r.constant (fun b x => x == b) ++ lengths r.characters String.length "len" ++
  lengths r.bytes String.utf8ByteSize "bytes" "len_bytes" ++
  optional "pattern" r.pattern p.regex ++
  optional "prefix" r.startsWith (flip p.stringPrefix) ++
  optional "suffix" r.endsWith (flip p.stringSuffix) ++
  optional "contains" r.contains (flip p.stringContains) ++
  optional "not_contains" r.notContains (fun s x => !p.stringContains x s) ++
  choices (· == ·) r.inside r.outside ++
  r.format.toList.map fun f => ⟨formatKey f, p.format f, f != .uriReference⟩

def bytes (p : Primitives) (r : BytesRules) : Program (List UInt8) :=
  optional "const" r.constant (fun b x => x == b) ++ lengths r.length List.length "len" ++
  optional "prefix" r.startsWith (flip p.bytesPrefix) ++
  optional "suffix" r.endsWith (flip p.bytesSuffix) ++
  optional "contains" r.contains (flip p.bytesContains) ++
  choices (· == ·) r.inside r.outside

def enumeration (r : EnumRules) : Program Int :=
  optional "const" r.constant (fun b x => x == b) ++
  enabled "defined_only" r.definedOnly r.declaredNumbers.contains ++
  choices (· == ·) r.inside r.outside

def distinct (p : Primitives) (vs : List Value) : Bool :=
  decide (vs.Pairwise (fun a b => (p.equal a b).toOption = some false))

end Program

namespace Standard
open Program

/-- The type index excludes malformed rule/subject pairs. -/
def Subject : Standard → Type
  | .signed _ | .enumeration _ | .timestamp _ | .duration _ => Int
  | .unsigned _ => Nat
  | .double .. => UInt64
  | .boolean _ => Bool
  | .string _ => String
  | .bytes _ => List UInt8
  | .repeated .. => List Value
  | .map _ => List (Value × Value)

def observe : (r : Standard) → r.Subject → Value
  | .signed _ | .enumeration _ => .signed
  | .unsigned _ => .unsigned
  | .double .. => .double
  | .boolean _ => .boolean
  | .string _ => .string
  | .bytes _ => .bytes
  | .timestamp _ => .timestamp
  | .duration _ => .duration
  | .repeated .. => .list
  | .map _ => .map

def program (p : Primitives) : (r : Standard) → Program r.Subject
  | .signed r | .timestamp r | .duration r => numeric NumericOrder.int r
  | .unsigned r => numeric NumericOrder.nat r
  | .double r finite => numeric p.doubleOrder r ++ enabled "finite" finite p.doubleFinite
  | .boolean c => optional "const" c (fun b (x : Bool) => x == b)
  | .string r => strings p r
  | .bytes r => Program.bytes p r
  | .enumeration r => Program.enumeration r
  | .repeated r unique => lengths r List.length "items" ++ enabled "unique" unique (distinct p)
  | .map r => lengths r List.length "pairs"

def ids (r : Standard) (family : String) : List RuleId :=
  (r.program (.ofCel default)).map (Test.ids family)

def isEmptyString : (r : Standard) → r.Subject → Bool
  | .string _, x => x.isEmpty
  | _, _ => false

def failureId (r : Standard) (p : Primitives) (family : String) (x : r.Subject) : Option String :=
  ((r.program p).first x).map (·.ruleId family (r.isEmptyString x))

end Standard
end Protovalidate.Schema
