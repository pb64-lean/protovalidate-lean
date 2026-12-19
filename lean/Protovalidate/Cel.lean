module

public import Protovalidate.Cel.Regex
public import Protovalidate.Cel.Format
public import Protovalidate.Cel.Time
public import Protovalidate.Cel.Decimal
public import Protovalidate.Cel.ParseDouble
public import Protovalidate.Cel.Numeric
public import Protovalidate.Cel.Unique
public meta import Lean.Elab.Term
public meta import Lean.Elab.Command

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

/-- Keep the read under the bounds check in native code. After proof
erasure a closed read such as the one in `#[][(0 : Int64)]?` could
otherwise be hoisted into module initialization. -/
@[noinline, never_extract] def Cel.arrayAt (xs : Array α) (i : Nat) (h : i < xs.size) : α :=
  xs[i]

instance : GetElem (Array α) Int64 α
    (fun xs i => 0 ≤ i.toInt ∧ i.toInt.toNat < xs.size) where
  getElem xs i h := Cel.arrayAt xs i.toInt.toNat h.2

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

-- Unicode White_Space, shared with the command-line parsers and matching
-- the strings.TrimSpace implementation of CEL's trim extension.
def trimSpace (s : String) := ((s.dropWhile whiteSpace).dropEndWhile whiteSpace).toString
where
  whiteSpace (c : Char) : Bool :=
    let n := c.toNat
    (9 ≤ n && n ≤ 13) || (0x2000 ≤ n && n ≤ 0x200a) ||
      [0x20,0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains n

/-- The same singleton represents a successful CEL null in generated
collections and their certificates. An absent computation uses Option. -/
inductive Source.Compiler.NullValue where
  | null
  deriving DecidableEq

export Source.Compiler (NullValue)

/-- With only an indexed-value hint, a batch iterator can be an array
element or a map key. Lean knows its actual storage width at elaboration. -/
class NumericInput (α : Type) where
  value : α → Numeric.Value

instance : NumericInput Int32 := ⟨fun n => Numeric.ofInt64 n.toInt64⟩
instance : NumericInput Int64 := ⟨Numeric.ofInt64⟩
instance : NumericInput UInt32 := ⟨fun n => Numeric.ofUInt64 n.toUInt64⟩
instance : NumericInput UInt64 := ⟨Numeric.ofUInt64⟩
instance : NumericInput Float32 := ⟨fun n => Numeric.ofFloat n.toFloat⟩
instance : NumericInput Float := ⟨Numeric.ofFloat⟩

/-- Lift a batch iterator at its actual width. An indexed value alone
does not determine the storage width of a numeric map key. -/
class NumericWidth (α : Type) (β : outParam Type) where
  widen : α → β

instance : NumericWidth Int32 Int64 := ⟨Int32.toInt64⟩
instance : NumericWidth Int64 Int64 := ⟨id⟩
instance : NumericWidth UInt32 UInt64 := ⟨UInt32.toUInt64⟩
instance : NumericWidth UInt64 UInt64 := ⟨id⟩
instance : NumericWidth Float32 Float := ⟨Float32.toFloat⟩
instance : NumericWidth Float Float := ⟨id⟩

/-- Promote at the actual storage width before choosing an operation
and its guard. Collection literals and conditional arms share these
same promoted element, key and value types. -/
class Operand (α : Type) (β : outParam Type) where
  promote : α → β

instance [NumericWidth α β] : Operand α β := ⟨NumericWidth.widen⟩
instance : Operand Duration Duration := ⟨google.protobuf.Duration.asCEL⟩
instance (priority := low) : Operand α α := ⟨id⟩
instance [Operand α β] : Operand (Option α) (Option β) := ⟨Option.map Operand.promote⟩
instance [Operand α β] : Operand (Array α) (Array β) := ⟨Array.map Operand.promote⟩
instance [Operand α β] : Operand (List α) (Array β) := ⟨fun xs => (xs.map Operand.promote).toArray⟩
instance [Operand κ ι] [Operand α β] [BEq ι] [Hashable ι] [BEq κ] [Hashable κ] :
    Operand (Std.HashMap κ α) (Std.HashMap ι β) where
  promote m := .ofList (m.toList.map fun (k,v) => (Operand.promote k, Operand.promote v))

/-- An intermediate batch field has no named Lean type. Let any surviving
use (including a lookup guard) determine it before defaulting an erased
use to Int64. Both instances can only supply the empty collection. -/
class EmptyLiteral (c : Type → Type) (α : Type) [EmptyCollection (c α)] where
  value : {xs : c α // xs = ∅}

instance [EmptyCollection (c α)] : EmptyLiteral c α := ⟨⟨∅, rfl⟩⟩
@[default_instance] instance [EmptyCollection (c Int64)] : EmptyLiteral c Int64 := ⟨⟨∅, rfl⟩⟩

def emptyLiteral (c : Type → Type) {α : Type} [EmptyCollection (c α)] [EmptyLiteral c α] : c α :=
  EmptyLiteral.value.val

/-- A CEL lookup uses a 64-bit key. Only query the protobuf map when the
key survives conversion to the stored type and back. -/
def lookupInt32? (m : Std.HashMap Int32 α) (key : Int64) : Option α :=
  if key.toInt32.toInt64 == key then m[key.toInt32]? else none

def lookupUInt32? (m : Std.HashMap UInt32 α) (key : UInt64) : Option α :=
  if key.toUInt32.toUInt64 == key then m[key.toUInt32]? else none

/-- A standalone [*] hint specifies only the result of indexing. Resolve
both the container and the index in Lean, since even a map with numeric
values can bind a string or Boolean key in `m.all(k, m[k] == 7)`. -/
class HintedLookup (ρ ι : Type) (α : outParam Type) where
  get? : ρ → ι → Option α

-- Peel only the receiver. A successful lookup can itself contain CEL null.
instance [HintedLookup ρ ι α] : HintedLookup (Option ρ) ι α :=
  ⟨fun xs i => xs.bind (HintedLookup.get? · i)⟩

/-- The actual operand determines the CEL scalar domain. A number can
participate in either a rounded comparison or an exact key lookup. -/
inductive Scalar where
  | null
  | number (n : Numeric.Value)
  | text (s : String)
  | flag (b : Bool)
  | bytes (b : ByteArray)
  | timestamp (nanos : Int)
  | duration (nanos : Int)

class ScalarInput (α : Type) where
  scalar : α → Scalar

instance [NumericInput α] : ScalarInput α := ⟨Scalar.number ∘ NumericInput.value⟩
instance : ScalarInput Scalar := ⟨id⟩
instance : ScalarInput Source.Compiler.NullValue := ⟨fun _ => .null⟩
instance : ScalarInput String := ⟨.text⟩
instance : ScalarInput Bool := ⟨.flag⟩
instance : ScalarInput ByteArray := ⟨.bytes⟩
instance : ScalarInput Timestamp := ⟨fun x => .timestamp x.toTotalNanos⟩
instance : ScalarInput Duration := ⟨fun x => .duration x.toTotalNanos⟩
instance [ScalarInput α] : ScalarInput (Option α) := ⟨fun x => x.elim .null ScalarInput.scalar⟩

def int64Range (r : Int) : Bool :=
  Int64.minValue.toInt ≤ r && r ≤ Int64.maxValue.toInt

/-- Both public tag types store arbitrary integers. Check the declared
domain before narrowing, even for a probe into a wider or unsigned map. -/
def Scalar.representable : Scalar → Bool
  | .number (.signed i) => int64Range i
  | .number (.unsigned u) => decide (u < 2^64)
  | .timestamp n => (google.protobuf.Timestamp.ofTotalNanos n).toTotalNanos == n
  | .duration n => (google.protobuf.Duration.ofTotalNanos n).toTotalNanos == n
  | _ => true

def ScalarInput.checked? [ScalarInput α] (a : α) : Option Scalar := do
  let s := scalar a
  guard s.representable
  match s with
  | .duration n => return .duration (Int64.ofIntClamp n).toInt
  | _ => return s

/-- The outer Option reports whether a literal element could be packed.
An absent collection is a successful CEL null (`some none`). A rejected
map key fails the enclosing construction, even several containers deep. -/
class LiteralElement (α : Type) (β : outParam Type) where
  pack? : α → Option β

-- Scalars already have a null tag. Share optional storage for the other
-- carriers so a missing record or array stays distinct from a present one.
instance (priority := high) [ScalarInput α] : LiteralElement α Scalar := ⟨ScalarInput.checked?⟩
instance [LiteralElement α β] : LiteralElement (Array α) (Option (Array β)) :=
  ⟨fun xs => some <$> xs.mapM LiteralElement.pack?⟩
instance [LiteralElement α β] : LiteralElement (List α) (Option (Array β)) :=
  ⟨fun xs => LiteralElement.pack? xs.toArray⟩
instance [LiteralElement α (Option β)] : LiteralElement (Option α) (Option β) :=
  ⟨fun x => x.elim (some none) LiteralElement.pack?⟩

/-- A descriptor-free field may be a bare Option or a non-null Lean value.
Failure to read the field is checked separately, before this test. -/
class IsNull (α : Type) where
  test : α → Bool

instance [IsNull α] : IsNull (Option α) := ⟨fun v => v.elim true IsNull.test⟩
instance : IsNull Source.Compiler.NullValue := ⟨fun _ => true⟩
instance : IsNull Scalar := ⟨fun s => s matches .null⟩
instance (priority := low) : IsNull α := ⟨fun _ => false⟩

-- A dynamic lookup in another domain misses, even when both keys
-- print the same way.
instance [ScalarInput ι] : HintedLookup (Array α) ι α where
  get? xs i := do
    let .number n ← ScalarInput.checked? i | none
    Numeric.lookup? xs n
instance [ScalarInput ι] : HintedLookup (List α) ι α where
  get? xs i := do
    let .number n ← ScalarInput.checked? i | none
    Numeric.lookup? xs n

-- Preserve the exact integer until the storage type is known. In
-- particular, a wrapped or truncated key must never hit an existing entry.
def lookupNumericKey? [BEq κ] [Hashable κ] [ScalarInput ι] (pack : Int → κ) (unpack : κ → Int)
    (m : Std.HashMap κ α) (key : ι) : Option α := do
  let .number value ← ScalarInput.checked? key | none
  let n : Int ← match value with
    | .signed i => pure i
    | .unsigned u => pure u
    | .double bits => (Numeric.doubleKey? bits).map (Sum.elim Int64.toInt (·.toNat))
  let k := pack n
  if unpack k == n then m[k]? else none

/-- CEL map equality observes keys and values independently of insertion order. -/
def mapEqBy [BEq κ] [Hashable κ] (equal : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size && a.all (fun k v => b[k]?.any (equal v)) &&
    b.all (fun k _ => a.contains k)

/-- Each entry must have exactly one matching key and the same value.
Checking both directions rules out many-to-one matches even for an
externally supplied key comparator. -/
def mapMatches (a : List (κ × α)) (b : List (ι × β))
    (keys : κ → ι → Bool) (values : α → β → Bool) : Bool :=
  a.all fun x =>
    b.filterMap (fun y => if keys x.1 y.1 then some (values x.2 y.2) else none) == [true]

/-- The reverse pass checks only the keys. Rechecking matching values
would double the recursive work at each level of a nested map. -/
def mapEqWith [BEq κ] [Hashable κ] [BEq ι] [Hashable ι]
    (a : Std.HashMap κ α) (b : Std.HashMap ι β)
    (keys : κ → ι → Bool) (values : α → β → Bool) : Bool :=
  a.size == b.size && mapMatches a.toList b.toList keys values &&
    mapMatches b.toList a.toList (flip keys) (fun _ _ => true)

private theorem mapMatches_iff (a : List (κ × α)) (b : List (ι × β))
    (keys : κ → ι → Bool) (values : α → β → Bool) :
    mapMatches a b keys values = true ↔
      mapMatches a b keys (fun _ _ => true) = true ∧
      ∀ x ∈ a, ∀ y ∈ b, keys x.1 y.1 = true → values x.2 y.2 = true := by
  have one (l : List Bool) : (l == [true]) = true ↔
      l.map (fun _ => true) = [true] ∧ ∀ v ∈ l, v = true := by
    match l with
    | [] | [_] | _::_::_ => simp
  conv =>
    lhs
    simp only [mapMatches, List.all_eq_true, one, List.map_filterMap, List.mem_filterMap]
  simp [mapMatches, apply_ite, forall_and]

theorem mapEqWith_flip [BEq κ] [Hashable κ] [BEq ι] [Hashable ι]
    (a : Std.HashMap κ α) (b : Std.HashMap ι β)
    (keys : κ → ι → Bool) (values : α → β → Bool) :
    mapEqWith a b keys values = mapEqWith b a (flip keys) (flip values) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mapEqWith, Bool.and_eq_true, beq_iff_eq]
  rw [mapMatches_iff _ _ keys values, mapMatches_iff _ _ (flip keys) (flip values)]
  unfold flip
  grind

/-- The six protobuf map-key carriers have three CEL equality domains.
Int represents every signed and unsigned key without loss. -/
class MapKey (κ : Type) where
  value : κ → Int ⊕ String ⊕ Bool

instance : MapKey Int32 := ⟨fun i => .inl i.toInt⟩
instance : MapKey Int64 := ⟨fun i => .inl i.toInt⟩
instance : MapKey UInt32 := ⟨fun i => .inl i.toNat⟩
instance : MapKey UInt64 := ⟨fun i => .inl i.toNat⟩
instance : MapKey String := ⟨fun s => .inr (.inl s)⟩
instance : MapKey Bool := ⟨fun b => .inr (.inr b)⟩

/-- Validate a dynamic literal key before constructing the map. The failure
case also supplies a legal storage type, so a rejected key need not itself
have hashing or equality instances. -/
class MapKeyValid (α : Type) (κ : outParam Type) where
  key? : α → Option κ

instance [MapKey κ] : MapKeyValid κ κ := ⟨some⟩
instance (priority := low) : MapKeyValid α Int64 := ⟨fun _ => none⟩

/-- Preserve the original tag for iteration. Storage and lookup identify
signed and unsigned keys by their exact mathematical integer. -/
inductive LiteralKey where
  | signed (i : Int) | unsigned (u : Nat) | text (s : String) | flag (b : Bool)

instance : ScalarInput LiteralKey where
  scalar
    | .signed i => .number (.signed i) | .unsigned u => .number (.unsigned u)
    | .text s => .text s | .flag b => .flag b

instance : MapKey LiteralKey where
  value
    | .signed i => .inl i | .unsigned u => .inl u
    | .text s => .inr (.inl s) | .flag b => .inr (.inr b)

instance : BEq LiteralKey := ⟨fun x y => MapKey.value x == MapKey.value y⟩

def LiteralKey.keyHash : Int ⊕ String ⊕ Bool → UInt64
  | .inl i => hash i
  | .inr (.inl s) => hash s
  | .inr (.inr b) => hash b

instance : Hashable LiteralKey := ⟨fun k => LiteralKey.keyHash (MapKey.value k)⟩

instance : EquivBEq LiteralKey where
  rfl {a} := beq_self_eq_true (MapKey.value a)
  symm := BEq.symm (α := Int ⊕ String ⊕ Bool)
  trans := BEq.trans (α := Int ⊕ String ⊕ Bool)

instance : LawfulHashable LiteralKey where
  hash_eq a b h := congrArg LiteralKey.keyHash (eq_of_beq (a := MapKey.value a) (b := MapKey.value b) h)

theorem LiteralKey.lookup_signed (m : Std.HashMap LiteralKey α) (i : Int) (u : Nat) (v : α) :
    (m.insert (.unsigned u) v)[LiteralKey.signed i]? = if i = (u : Int) then some v else m[LiteralKey.signed i]? := by
  rw [Std.HashMap.getElem?_insert]
  change (if (Sum.inl (u : Int) : Int ⊕ String ⊕ Bool) == .inl i then _ else _) = _
  simp only [beq_iff_eq, Sum.inl.injEq, eq_comm (a := i) (b := (u : Int))]

def LiteralKey.of? [ScalarInput α] (a : α) : Option LiteralKey := do
  match ← ScalarInput.checked? a with
  | .number (.signed i) => some (.signed i)
  | .number (.unsigned u) => some (.unsigned u)
  | .text s => some (.text s)
  | .flag b => some (.flag b)
  | _ => none

instance : MapKeyValid Scalar LiteralKey := ⟨LiteralKey.of?⟩
instance : MapKeyValid LiteralKey LiteralKey := ⟨LiteralKey.of?⟩
instance [MapKeyValid α κ] : MapKeyValid (Option α) κ := ⟨(·.bind MapKeyValid.key?)⟩

-- Compare the validated CEL key, independently of its Lean storage.
def MapKeyValid.value? [MapKeyValid α κ] [MapKey κ] (x : α) : Option (Int ⊕ String ⊕ Bool) :=
  (key? x).map MapKey.value

-- Reconcile a concrete map with a sibling that stores checked keys.
-- Reuse the literal's exact signed/unsigned identity at every depth.
instance [BEq κ] [Hashable κ] [MapKeyValid κ τ] [ScalarInput τ] [LiteralElement α β] :
    LiteralElement (Std.HashMap κ α) (Option (Std.HashMap LiteralKey β)) where
  pack? m := do
    let entries ← m.toList.mapM fun (k,v) => do
      return (← LiteralKey.of? (← MapKeyValid.key? k), ← LiteralElement.pack? v)
    return some (.ofList entries)

theorem LiteralElement.pack_map_isSome [BEq κ] [Hashable κ] [MapKey κ] [ScalarInput κ]
    [LiteralElement α β] (m : Std.HashMap κ α) :
    (pack? m).isSome = m.all fun k v => (LiteralKey.of? k).isSome && (pack? v).isSome := by
  have pureBind {γ δ : Type} (x : Option γ) (f : γ → δ) :
      (x.bind fun y => some (f y)).isSome = x.isSome := by cases x <;> rfl
  have all {γ δ : Type} (f : γ → Option δ) (l : List γ) :
      (l.mapM f).isSome = l.all (fun x => (f x).isSome) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, List.all_cons]
      cases f x <;> simp [pureBind, ih]
  rw [← Std.HashMap.all_toList]
  simp only [pack?, MapKeyValid.key?, Option.bind_eq_bind, Option.pure_def, Option.bind_some, pureBind, all]
  congr 1
  funext e
  cases LiteralKey.of? e.1 <;> cases pack? e.2 <;> rfl

-- A query can miss without being a legal stored key. An integral
-- double probes its exact integer, never a rounded comparison.
def LiteralKey.probe? [ScalarInput ι] (key : ι) : Option LiteralKey :=
  match ScalarInput.scalar key with
  | .number (.double bits) =>
    (Numeric.doubleKey? bits).map (Sum.elim (.signed ·.toInt) (.unsigned ·.toNat))
  | _ => LiteralKey.of? key

class KeyProbe (ι : Type) where
  value? : ι → Option (Int ⊕ String ⊕ Bool)
  -- A null or unrelated domain misses. An unrepresentable scalar fails
  -- evaluation before membership can interpret the lookup as a miss.
  valid : ι → Bool := fun _ => true

instance (priority := low) [MapKeyValid ι κ] [MapKey κ] : KeyProbe ι where
  value? := MapKeyValid.value?
instance [ScalarInput ι] : KeyProbe ι where
  value? i := (LiteralKey.probe? i).map MapKey.value
  valid i := (ScalarInput.scalar i).representable
instance [KeyProbe ι] : KeyProbe (Option ι) where
  value? i := i.bind KeyProbe.value?
  valid i := i.all KeyProbe.valid

/-- Validate stored keys and tagged values before observing a whole value.
Skip the traversal entirely for carriers without checks. -/
class MapKeys (α : Type) where
  check? : Option (α → Bool)

def MapKeys.valid [MapKeys α] (x : α) : Bool := check?.all (· x)

-- The outer Option separates an invalid stored key from a clean miss.
-- Check every entry, even if another entry already matched the probe.
def checkedLookup? [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap κ α) (i : ι) : Option (Option α) :=
  let needle := KeyProbe.value? i
  m.foldM (init := none) fun hit key v => do
    let k ← MapKeyValid.value? key
    guard (MapKeys.valid v)
    return if some k == needle then some v else hit

abbrev optionalLookup? [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap (Option κ) α) (i : ι) := checkedLookup? m i

-- A read fails on either a miss or an error. Presence and membership
-- must distinguish the two, even when the selected value is itself null.
def checkedMember? [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap κ α) (i : ι) : Option Bool :=
  (checkedLookup? m i).map Option.isSome

-- Resolve stored keys by their validated CEL identity, including aliases.
-- Only a value read may collapse a failed check and a missing entry.
instance [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι] [MapKeys α] :
    HintedLookup (Std.HashMap κ α) ι α :=
  ⟨fun m i => (checkedLookup? m i).join⟩

/-- CEL list membership compares elements, including binary64 promotion.
Map membership looks up the exact key, even above the binary64 precision
limit. A lone [*] field hint cannot distinguish these containers. -/
class InMembership (ρ ι : Type) where
  search? : ρ → ι → Option Bool

-- Resolve batch selections on the actual receiver. A map uses the original
-- CEL spelling, while a structure uses the generated protobuf projection.
-- Only a read needs a fallback carrier for an absent field.
open Lean Meta Elab Term in
private meta def fieldAccess (recv : Syntax) (field : Name) (key : Option String)
    (carrier : Option Syntax) : TermElabM Expr := do
  let name := field.toString (escape := false)
  let missing := do
    let some ty := carrier | return ← mkAppM ``Option.some #[mkConst ``Bool.false]
    mkAppOptM ``Option.none #[some (← elabType ty)]
  let rec access (x t : Expr) : TermElabM Expr := do
    if let .app (.const ``Option _) α := t then
      return ← withLocalDeclD `v α fun v => do
        let f ← mkLambdaFVars #[v] (← access v α)
        if carrier.isSome then mkAppM ``Option.bind #[x,f] else mkAppM ``Option.elim #[x, ← missing, f]
    tryPostponeIfMVar t
    if t.getAppFn.isMVar then throwErrorAt recv "cannot infer the CEL field receiver type"
    if t.isAppOf ``Std.HashMap then
      -- A computed receiver may still be inferring its value type. Wait
      -- for it before choosing the stored-value validation instance.
      if t.hasMVar then tryPostpone
      let probe := mkStrLit (key.getD name)
      if carrier.isSome then return ← mkAppM ``HintedLookup.get? #[x, probe]
      return ← mkAppM ``InMembership.search? #[x, probe]
    let some owner := t.getAppFn.constName? | return ← missing
    -- Only records expose structure fields to CEL. In particular, Array.toList
    -- and the seconds and nanos of a time value are implementation details.
    unless isStructure (← getEnv) owner do return ← missing
    if [``Array, ``List, ``ULift, ``PLift, ``Subtype, ``Fin, ``BitVec, ``Char, ``Int8, ``Int16,
        ``ISize, ``UInt8, ``UInt16, ``USize].contains owner then return ← missing
    if (← synthInstance? (mkApp (mkConst ``ScalarInput) t)).isSome then return ← missing
    let env ← getEnv
    let has := owner.str ("has_" ++ name)
    let getter := owner.str (name ++ "D")
    -- A sibling projection can have the same name and even the same
    -- signature as a generated accessor. Only accept unary methods.
    let accessor? (n : Name) (expected : Option Expr := none) : TermElabM (Option Expr) := do
      if env.isProjectionFn n || !env.contains n then return none
      let some y ← observing? (mkAppM n #[x]) | return none
      let result ← inferType y
      if result.isForall || result.hasMVar then return none
      if let some ty := expected then
        unless ← isDefEq result ty do return none
      return some y
    let present ← accessor? has (some (mkConst ``Bool))
    -- Oneof arms expose the generated accessor family, but only the
    -- group itself is a structure projection. Do not expose other methods.
    let some _ := findField? env owner field | do
      let some test := present | return ← missing
      let some arm ← accessor? (owner ++ field) | return ← missing
      let some value ← accessor? getter (some (← inferType arm)) | return ← missing
      return ← mkAppM ``Option.some #[if carrier.isSome then value else test]
    let v ← mkProjection x field
    let ty ← whnf (← inferType v)
    if carrier.isNone then
      let test ← match present with
        | some p => pure p
        | none => if ty.isAppOf ``Option then mkAppM ``Option.isSome #[v] else pure (mkConst ``Bool.true)
      return ← mkAppM ``Option.some #[test]
    let value ← if ty.isAppOf ``Option then accessor? getter (some ty.appArg!) else pure none
    mkAppM ``Option.some #[value.getD v]
  let x ← elabTerm recv none
  -- A type alias can hide another Option. Normalize just the receiver
  -- spine, stopping before any field types or map instances.
  let t ← Meta.transform (← inferType x) (pre := fun t => do
    let t ← whnf t
    return if t.isAppOfArity ``Option 1 then .continue (some t) else .done t)
  access x t

elab:max "cel_field% " recv:term:max field:ident key:(str)? carrier:term:max : term =>
  fieldAccess recv field.getId (key.map (·.getString)) (some carrier)

elab:max "cel_has?% " recv:term:max field:ident key:(str)? : term =>
  fieldAccess recv field.getId (key.map (·.getString)) none

-- Retain the Boolean interface for callers testing presence directly.
open Lean Meta in
elab:max "cel_has% " recv:term:max field:ident key:(str)? : term => do
  let p ← fieldAccess recv field.getId (key.map (·.getString)) none
  mkAppM ``Option.getD #[p, mkConst ``Bool.false]

/-- A [*] hint describes the indexed value α. Lean supplies the container
and hence the iteration type ι after projecting any enum elements. -/
inductive Hinted (α : Type) : Type → Type 1 where
  | sequence (xs : List α) : Hinted α Int32
  | map [BEq κ] [Hashable κ] (m : Std.HashMap κ α)
      (key : κ → Option (Int ⊕ String ⊕ Bool)) : Hinted α κ

class HintedCollection (ρ : Type) (α ι : outParam Type) where
  view : ρ → Hinted α ι

instance : HintedCollection (Array α) α Int32 := ⟨fun xs => .sequence xs.toList⟩
instance : HintedCollection (List α) α Int32 := ⟨.sequence⟩
instance [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] :
    HintedCollection (Std.HashMap κ α) α κ := ⟨fun m => .map m MapKeyValid.value?⟩

-- A scalar has no indexed values. A key outside a collection's domain
-- cannot produce a value either. Selection and indexing require a hit,
-- whereas has() observes the absence directly.
instance (priority := low - 1) : HintedLookup ρ ι ρ := ⟨fun _ _ => none⟩
instance (priority := low) [HintedCollection ρ α κ] : HintedLookup ρ ι α := ⟨fun _ _ => none⟩

/-- Project enum elements, keeping maps intact. A map iterates over
keys and must still support exact membership by key after projection. -/
class EnumItems (outer : Bool) (ρ : Type) (α : outParam Type) (c : outParam (Type → Type)) where
  project {β : Type} : ρ → (α → β) → c β

-- Follow the actual containers down to each enum. Optional storage may
-- wrap the collection, individual elements, or both.
instance (priority := low) : EnumItems outer α α (fun β => β) := ⟨fun x f => f x⟩
instance [EnumItems false ρ α c] : EnumItems outer (Array ρ) α (fun β => Array (c β)) :=
  ⟨fun xs f => xs.map (EnumItems.project (outer := false) · f)⟩
instance [EnumItems false ρ α c] : EnumItems outer (List ρ) α (fun β => List (c β)) :=
  ⟨fun xs f => xs.map (EnumItems.project (outer := false) · f)⟩
instance [EnumItems outer ρ α c] : EnumItems outer (Option ρ) α (fun β => Option (c β)) :=
  ⟨fun xs f => xs.map (EnumItems.project (outer := outer) · f)⟩
instance [BEq κ] [Hashable κ] [EnumItems false ρ α c] :
    EnumItems true (Std.HashMap κ ρ) α (fun _ => Std.HashMap κ ρ) :=
  ⟨fun m _ => m⟩
instance [BEq κ] [Hashable κ] [EnumItems false ρ α c] :
    EnumItems false (Std.HashMap κ ρ) α (fun β => Std.HashMap κ (c β)) :=
  ⟨fun m f => m.map (fun _ v => EnumItems.project (outer := false) v f)⟩

instance (priority := low) : MapKeys α := ⟨none⟩
-- CEL treats both protobuf time values as atomic scalars.
instance : MapKeys Timestamp := ⟨none⟩
instance : MapKeys Duration := ⟨none⟩
instance : MapKeys Scalar := ⟨some Scalar.representable⟩
instance : MapKeys LiteralKey := ⟨some (Scalar.representable ∘ ScalarInput.scalar)⟩
instance [MapKeys α] : MapKeys (Option α) := ⟨MapKeys.check?.map fun f x => x.all f⟩
instance [MapKeys α] : MapKeys (Array α) := ⟨MapKeys.check?.map fun f xs => xs.all f⟩
instance [MapKeys α] : MapKeys (List α) := ⟨MapKeys.check?.map fun f xs => xs.all f⟩
instance [MapKeys α] [MapKeys β] : MapKeys (α × β) where
  check? := match MapKeys.check? (α := α), MapKeys.check? (α := β) with
    | none, none => none
    | a, b => some fun (x,y) => a.all (· x) && b.all (· y)
instance [MapKeys α] [MapKeys β] : MapKeys (Sum α β) where
  check? := match MapKeys.check? (α := α), MapKeys.check? (α := β) with
    | none, none => none
    | a, b => some (Sum.elim (fun x => a.all (· x)) (fun y => b.all (· y)))
instance [BEq κ] [Hashable κ] [MapKeyValid κ ι] [MapKeys α] : MapKeys (Std.HashMap κ α) where
  check? := some fun m => m.all fun k v => (MapKeyValid.key? k).isSome && MapKeys.valid v

instance (priority := low) [MapKeys α] : LiteralElement α (Option α) where
  pack? x := do
    guard (MapKeys.valid x)
    return some x

-- The recursive comparison can now use the pure, verified map comparator.
def HintedCollection.compareValid [HintedCollection ρ α ι] [HintedCollection σ β κ]
    (a : ρ) (b : σ) (equal : α → β → Bool) : Bool :=
  match HintedCollection.view a, HintedCollection.view b with
  | .sequence xs, .sequence ys => listEqBy xs ys equal
  | @Hinted.map _ _ _ _ m key, @Hinted.map _ _ _ _ n other =>
    mapEqWith m n (fun k j => key k == other j) equal
  | _, _ => false

def hintedEq [HintedCollection ρ α ι] [HintedCollection σ β κ] [MapKeys ρ] [MapKeys σ]
    (a : ρ) (b : σ) (equal : α → β → Bool) : Bool :=
  MapKeys.valid a && MapKeys.valid b && HintedCollection.compareValid a b equal

/-- An empty map nested inside a literal has no key or value of its own.
Borrow the other container's carriers without assuming it is a map. -/
def hintedMapEq [HintedCollection ρ α κ] [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ]
    [MapKeys ρ] [MapKeys (Std.HashMap κ α)]
    (other : ρ) (m : Std.HashMap κ α) (equal : α → α → Bool) : Bool :=
  hintedEq other m equal

/-- A batch key can be unrelated to the indexed value's domain. Resolve
comparison on the actual operands. NaN has no ordering and equals nothing. -/
class ScalarOrder (α β : Type) where
  compare? : α → β → Option Ordering

instance [ScalarInput α] [ScalarInput β] : ScalarOrder α β where
  compare? a b := do
    match ← ScalarInput.checked? a, ← ScalarInput.checked? b with
    | .number x, .number y => Numeric.compare x y
    | .text x, .text y => some (compare x y)
    | .bytes x, .bytes y => some (compare x y)
    | .flag x, .flag y => some (compare x y)
    | .timestamp x, .timestamp y | .duration x, .duration y => some (compare x y)
    | _,_ => none

-- CEL has no ordering for collections, including in comparisons with
-- scalar keys. Collection equality below compares elements recursively.
instance (priority := low) : ScalarOrder α β := ⟨fun _ _ => none⟩
instance [ScalarOrder α β] : ScalarOrder (Option α) β :=
  ⟨fun a b => a.bind (ScalarOrder.compare? · b)⟩
instance [ScalarOrder α β] : ScalarOrder α (Option β) :=
  ⟨fun a b => b.bind (ScalarOrder.compare? a)⟩

class CelEq (α β : Type) where
  compareValid : α → β → Bool

/-- Keep key errors distinct from a successful inequality, including
under negation. Validate each input once, before recursive comparison. -/
def CelEq.equal? [CelEq α β] [MapKeys α] [MapKeys β] (a : α) (b : β) : Option Bool := do
  guard (MapKeys.valid a && MapKeys.valid b)
  return compareValid a b

def CelEq.equal [CelEq α β] [MapKeys α] [MapKeys β] (a : α) (b : β) : Bool :=
  (equal? a b).getD false

theorem LiteralKey.comparison_defined [MapKeys α] [MapKeys β]
    [CelEq (Std.HashMap LiteralKey α) β] [CelEq β (Std.HashMap LiteralKey α)]
    (m : Std.HashMap LiteralKey α) (b : β) :
    let ok := (m.all fun k v => (ScalarInput.scalar k).representable && MapKeys.valid v) && MapKeys.valid b
    (CelEq.equal? m b).isSome = ok ∧ (CelEq.equal? b m).isSome = ok := by
  have valid (k : LiteralKey) : (LiteralKey.of? k).isSome = (ScalarInput.scalar k).representable := by
    simp only [LiteralKey.of?, ScalarInput.checked?]
    cases (ScalarInput.scalar k).representable <;> cases k <;> rfl
  have check : MapKeys.valid m = m.all fun k v => (ScalarInput.scalar k).representable && MapKeys.valid v := by
    change (m.all fun k v => (LiteralKey.of? k).isSome && MapKeys.valid v) = _
    simp only [valid]
  simp only [CelEq.equal?, check, Bool.and_comm (MapKeys.valid b)]
  cases m.all (fun k v => (ScalarInput.scalar k).representable && MapKeys.valid v) &&
    MapKeys.valid b <;> exact ⟨rfl, rfl⟩

-- Comparing with null never requires equality on the payload. Resolve this
-- before peeling Options. At (null, null) both directions reduce to true.
instance (priority := high + 1) [IsNull α] : CelEq NullValue α := ⟨fun _ x => IsNull.test x⟩
instance (priority := high) [IsNull α] : CelEq α NullValue := ⟨fun x _ => IsNull.test x⟩

-- The absence of an ordering says nothing about equality. In particular,
-- comparing collections must require a comparator for their elements.
instance [ScalarInput α] [ScalarInput β] : CelEq α β where
  compareValid a b := match ScalarInput.scalar a, ScalarInput.scalar b with
    | .null, .null => true
    | x, y => ScalarOrder.compare? x y == some .eq

instance (priority := low) [BEq α] : CelEq α α := ⟨(· == ·)⟩

instance [CelEq α γ] [CelEq β δ] : CelEq (α × β) (γ × δ) :=
  ⟨fun a b => CelEq.compareValid a.1 b.1 && CelEq.compareValid a.2 b.2⟩

instance [CelEq α γ] [CelEq β δ] : CelEq (Sum α β) (Sum γ δ) where
  compareValid
    | .inl a, .inl b => CelEq.compareValid a b
    | .inr a, .inr b => CelEq.compareValid a b
    | _, _ => false

instance [CelEq α β] [IsNull β] : CelEq (Option α) β :=
  ⟨fun a b => a.elim (IsNull.test b) (CelEq.compareValid · b)⟩
instance [CelEq α β] [IsNull α] : CelEq α (Option β) :=
  ⟨fun a b => b.elim (IsNull.test a) (CelEq.compareValid a)⟩

instance [HintedCollection ρ α ι] [HintedCollection σ β κ] [CelEq α β] : CelEq ρ σ :=
  ⟨fun a b => HintedCollection.compareValid a b CelEq.compareValid⟩

-- These domains are disjoint. A [*] iterator can be a scalar map key
-- even when the indexed value is a collection or a product.
instance [ScalarInput α] [HintedCollection ρ β ι] : CelEq α ρ := ⟨fun _ _ => false⟩
instance [ScalarInput α] [HintedCollection ρ β ι] : CelEq ρ α := ⟨fun _ _ => false⟩
instance [ScalarInput α] : CelEq α (β × γ) := ⟨fun _ _ => false⟩
instance [ScalarInput α] : CelEq (β × γ) α := ⟨fun _ _ => false⟩
instance [HintedCollection ρ α ι] : CelEq ρ (β × γ) := ⟨fun _ _ => false⟩
instance [HintedCollection ρ α ι] : CelEq (β × γ) ρ := ⟨fun _ _ => false⟩

-- A nested empty literal can leave one carrier open. Use the opposite
-- collection's type only when normal heterogeneous inference is stuck.
@[default_instance] abbrev sameCollectionEq [HintedCollection ρ α ι] [CelEq α α] :
    CelEq ρ ρ := inferInstance

/-- A [*] iterator may be a scalar key even when its indexed value is
a collection. An empty string, an empty list and an empty map are distinct. -/
class EmptyMatch (ρ : Type) where
  test : ρ → (map : Bool) → Bool

instance (priority := low) : EmptyMatch α := ⟨fun _ _ => false⟩
instance [EmptyMatch α] : EmptyMatch (Option α) := ⟨fun x m => x.any (EmptyMatch.test · m)⟩
instance : EmptyMatch (Array α) := ⟨fun xs map => !map && xs.isEmpty⟩
instance : EmptyMatch (List α) := ⟨fun xs map => !map && xs.isEmpty⟩
instance [BEq κ] [Hashable κ] : EmptyMatch (Std.HashMap κ α) := ⟨fun m map => map && m.isEmpty⟩

def EmptyMatch.test? [EmptyMatch α] [MapKeys α] (x : α) (map : Bool) : Option Bool := do
  guard (MapKeys.valid x)
  return test x map

open Lean Meta Elab Term in
private meta def registerCheck (ty inst : Expr) : TermElabM Unit := do
  let aux ← mkAuxName `celMapKeys
  discard <| mkAuxDefinition aux ty inst
  registerInstance aux .local 1000
  resetSynthInstanceCache

-- Instance search stops at an ordinary def. Reuse the underlying
-- instance locally only when the alias has no specialized implementation.
-- Any trailing class parameters are outputs, determined by that instance.
open Lean Meta Elab Term in
private meta def aliasCheck (target base : Expr) (fallback : Name) : TermElabM Unit := do
  let resolve (cls : Expr) := do
    let (outputs, _, _) ← forallMetaTelescope (← inferType cls)
    synthInstance? (mkAppN cls outputs)
  if let some current ← resolve target then
    unless current.isAppOf fallback do return
  let some inst ← resolve base | return
  if inst.isAppOf fallback then return
  let args := (← inferType inst).getAppArgs
  registerCheck (mkAppN target (args.extract base.getAppNumArgs)) inst

-- Keys use MapKeyValid rather than the value's MapKeys instance. Expose
-- the underlying key conversion at a def alias, including inside Option.
open Lean Meta Elab Term in
private meta def keyChecks : Nat → Expr → TermElabM Unit
  | 0, _ => throwError "excessive CEL batch key nesting"
  | n+1, key => do
    let t ← whnf key
    if t.isAppOf ``Option then keyChecks n t.appArg!
    if t == key then return
    let cls := mkApp (mkConst ``MapKeyValid)
    aliasCheck (cls key) (cls t) ``instMapKeyValidInt64

-- Only the importing Lean module knows the fields of a batch record.
-- Derive its check bottom up so containers see their elements' instances.
-- A cycle with checked data needs an explicit recursive instance.
open Lean Meta Elab Term in
private meta def recordChecks (path : List Expr) : Nat → Expr → TermElabM (Bool × List Expr)
  | 0, _ => throwError "excessive CEL batch type nesting"
  | n+1, type => do
    let t ← whnf type
    let some name := t.getAppFn.constName? | return (false, [])
    unless (← whnf (← inferType t)).isType0 do return (false, [])
    if t != type then
      let result ← recordChecks path n t
      -- An alias can be null or empty even if it carries no stored keys.
      -- Install these before enclosing containers capture their instances.
      let lift := fun cls fallback => aliasCheck (mkApp cls type) (mkApp cls t) fallback
      if result.1 then lift (mkConst ``MapKeys) ``instMapKeys
      lift (mkConst ``IsNull) ``instIsNull
      lift (mkConst ``EmptyMatch) ``instEmptyMatch
      -- The other total fallbacks can likewise lose CEL semantics by
      -- keeping raw storage, structural equality or an invalid probe.
      lift (mkConst ``KeyProbe) ``instKeyProbeOfMapKeyValidOfMapKey
      lift (mkConst ``Operand) ``instOperand
      lift (mkConst ``LiteralElement) ``instLiteralElementOptionOfMapKeys
      for outer in [``Bool.false, ``Bool.true] do
        lift (mkApp (mkConst ``EnumItems) (mkConst outer)) ``instEnumItems
      let eq := fun x => mkApp2 (mkConst ``CelEq) x x
      aliasCheck (eq type) (eq t) ``instCelEqOfBEq
      return result
    if [``Option, ``Array, ``List].contains name then return ← recordChecks path n t.appArg!
    if name == ``Prod || name == ``Sum then
      let (a, left) ← recordChecks path n t.appFn!.appArg!
      let (b, right) ← recordChecks path n t.appArg!
      return (a || b, left ++ right)
    if name == ``Std.HashMap then
      keyChecks n t.getAppArgs[0]!
      let (_, cycles) ← recordChecks path n t.getAppArgs[1]!
      return (true, cycles)
    let supplied := !(← synthInstance (mkApp (mkConst ``MapKeys) t)).isAppOf ``instMapKeys
    let env ← getEnv
    let some (.inductInfo info) := env.find? name | return (supplied, [])
    if path.contains t then return if supplied then (true, []) else (false, [t])
    let ctorType := fun ctor => inferType (mkAppN (mkConst ctor t.getAppFn.constLevels!)
      (t.getAppArgs.extract 0 info.numParams))
    -- An explicit validator owns the whole value. Its fields can still be
    -- evaluated independently, so discover aliases in every closed payload.
    if supplied then
      for ctor in info.ctors do
        forallTelescope (← ctorType ctor) fun fields _ => do
          for field in fields do
            let ty ← inferType field
            unless ty.hasFVar do discard <| recordChecks (t :: path) n ty
      return (true, [])
    let checkFields := fun (values : Array Expr) => do
      let mut fields := []
      let mut cycles := []
      for v in values do
        let ty ← inferType v
        if ty.hasFVar && (← whnf (← inferType ty)).isType0 then
          throwError "dependent batch type {t} needs a Cel.MapKeys instance"
        let (needed, back) ← recordChecks (t :: path) n ty
        cycles := back ++ cycles
        if needed then fields := (← mkAppM ``MapKeys.valid #[v]) :: fields
      let first :: rest := fields | return (none, cycles)
      return (some (rest.foldl (mkApp2 (mkConst ``Bool.and)) first), cycles)
    let (check, cycles) ← withLocalDeclD `x t fun x => do
      if isStructure env name then
        let mut fields := #[]
        for field in getStructureFields env name do
          let v ← mkProjection x field
          -- Unknown wire fields are indexed by protobuf field number. Match
          -- the storage type too, so a user field cannot hide a CEL map.
          if [`«Unknown.Fields», `_unknownFields, `unknownFields].contains field &&
              (← isDefEq (← inferType v) (mkConst ``Protobuf.Encoding.Generated.UnknownFields)) then continue
          fields := fields.push v
        let (body, cycles) ← checkFields fields
        return (← body.mapM fun b => mkLambdaFVars #[x] b, cycles)
      -- Use casesOn to check just the active constructor. Instantiate its
      -- parameters first, so each payload gets its concrete validator.
      if info.numIndices != 0 then throwError "indexed batch type {t} needs a Cel.MapKeys instance"
      let us := t.getAppFn.constLevels!
      let motive ← mkLambdaFVars #[x] (mkConst ``Bool)
      let cases := Lean.mkConst (mkCasesOnName name) (.one :: us)
      let mut body := mkApp2 (mkAppN cases t.getAppArgs) motive x
      let mut needed := false
      let mut cycles := []
      for ctor in info.ctors do
        let (branch, used, back) ← forallTelescope (← ctorType ctor) fun ys _ => do
          let (test, back) ← checkFields ys
          return (← mkLambdaFVars ys (test.getD (mkConst ``Bool.true)), test.isSome, back)
        body := mkApp body branch
        needed := needed || used
        cycles := back ++ cycles
      unless needed do return (none, cycles)
      return (some (← mkLambdaFVars #[x] body), cycles)
    let some f := check | return (false, cycles.eraseDups)
    if cycles.contains t then throwError "recursive batch type {t} needs a Cel.MapKeys instance"
    let inst ← mkAppM ``MapKeys.mk #[← mkAppM ``Option.some #[f]]
    registerCheck (mkApp (mkConst ``MapKeys) t) inst
    return (true, cycles)

open Lean Elab Command in
elab "cel_map_keys% " ty:term:max : command => liftTermElabM do
  let t ← instantiateMVars (← Term.elabType ty)
  discard <| recordChecks [] (← MonadRecDepth.getMaxRecDepth) t

instance [CelEq ι α] [MapKeys ι] [MapKeys α] : InMembership (Array α) ι where
  search? xs i := do
    guard (MapKeys.valid i && MapKeys.valid xs)
    return xs.any (CelEq.compareValid i)
instance [CelEq ι α] [MapKeys ι] [MapKeys α] : InMembership (List α) ι where
  search? xs i := do
    guard (MapKeys.valid i && MapKeys.valid xs)
    return containsBy CelEq.compareValid i xs
instance [InMembership ρ ι] : InMembership (Option ρ) ι :=
  ⟨fun xs i => xs.bind (InMembership.search? · i)⟩
instance [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι] [MapKeys α] :
    InMembership (Std.HashMap κ α) ι := ⟨checkedMember?⟩

-- A dynamic scalar receiver is a type error, including under negation.
instance (priority := low) : InMembership α ι := ⟨fun _ _ => none⟩

-- Checked lookup validates exactly the same entries as whole-map equality.
theorem checkedMember_valid [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap κ α) (i : ι) :
    checkedMember? m i =
      if MapKeys.valid m then some (checkedLookup? m i).join.isSome else none := by
  have h : (checkedLookup? m i).isSome = MapKeys.valid m := by
    change _ = m.all (fun k v => (MapKeyValid.key? k).isSome && MapKeys.valid v)
    unfold checkedLookup?
    rw [Std.HashMap.foldM_eq_foldlM_toList, ← Std.HashMap.all_toList]
    generalize m.toList = entries
    generalize (none : Option α) = hit
    induction entries generalizing hit with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldlM_cons, List.all_cons, MapKeyValid.value?]
      cases MapKeyValid.key? x.1 with
      | none => rfl
      | some k =>
        cases MapKeys.valid x.2 with
        | false => rfl
        | true => exact ih _
  rw [← h, checkedMember?]
  cases checkedLookup? m i <;> rfl

-- The public operations agree for every key carrier, even when the
-- selected value is optional or an unrelated entry fails validation.
theorem mapSearch_checked [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap κ α) (i : ι) :
    InMembership.search? m i =
      if MapKeys.valid m then some (HintedLookup.get? m i).isSome else none :=
  checkedMember_valid m i

theorem mapRead_invalid [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    [MapKeys α] (m : Std.HashMap κ α) (i : ι) (h : MapKeys.valid m = false) :
    HintedLookup.get? m i = none := by
  have failed := checkedMember_valid m i
  simp only [checkedMember?, h, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at failed
  change (checkedLookup? m i).join = none
  rw [failed]
  rfl

-- With no value-specific check, only the stored keys can fail.
theorem checkedLookup_membership [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    (m : Std.HashMap κ α) (i : ι) :
    checkedMember? m i =
      if m.all (fun k _ => (MapKeyValid.key? k).isSome)
      then some (checkedLookup? m i).join.isSome else none := by
  simpa only [MapKeys.valid, MapKeys.check?, Option.all, Bool.and_true] using checkedMember_valid m i

theorem optionalLookup_membership [BEq κ] [Hashable κ] [MapKeyValid κ τ] [MapKey τ] [KeyProbe ι]
    (m : Std.HashMap (Option κ) α) (i : ι) :
    InMembership.search? m i =
      if m.all (fun k _ => (MapKeyValid.key? k).isSome)
      then some (HintedLookup.get? m i).isSome else none :=
  checkedLookup_membership m i

theorem LiteralKey.membership [KeyProbe ι] (m : Std.HashMap LiteralKey α) (i : ι) :
    InMembership.search? m i =
      if m.all (fun k _ => (MapKeyValid.key? k).isSome)
      then some (HintedLookup.get? m i).isSome else none :=
  checkedLookup_membership m i

/-- Boolean conjunction and disjunction can absorb an error on either side. -/
def logical (conjunction : Bool) (l r : Option Bool) : Option Bool :=
  if conjunction then
    if l = some true ∧ r = some true then some true
    else if l = some false ∨ r = some false then some false else none
  else
    if l = some true ∨ r = some true then some true
    else if l = some false ∧ r = some false then some false else none

def boolEq (l r : Option Bool) : Option Bool :=
  l.bind fun a => r.bind fun b => some (a == b)

/-- A dynamic comprehension must enter a real collection before its
body can run. A scalar is an error, even for a constant predicate. -/
class Iteration (ρ : Type) (α : outParam Type) where
  items? : ρ → Option (List α)

instance [CollectionList ρ α] : Iteration ρ α := ⟨some ∘ toList⟩
instance [BEq κ] [Hashable κ] [MapKeys (Std.HashMap κ α)] : Iteration (Std.HashMap κ α) κ where
  items? m := do
    guard (MapKeys.valid m)
    return toList m
instance [Iteration ρ α] : Iteration (Option ρ) α := ⟨(·.bind Iteration.items?)⟩
instance (priority := low) : Iteration ρ ρ := ⟨fun _ => none⟩

theorem LiteralKey.iteration_defined [MapKeys α] (m : Std.HashMap LiteralKey α) :
    (Iteration.items? m).isSome = MapKeys.valid m := by
  simp only [Iteration.items?]
  cases MapKeys.valid m <;> rfl

-- Put the input first so Lean knows the actual binder type when it
-- elaborates a field selection in the body of a batch transformation.
abbrev mapItems (xs : List α) (f : α → Option β) := xs.mapM f
abbrev filterItems (xs : List α) (f : α → Option Bool) := xs.filterM f

def existsOne (xs : List α) (p : α → Option Bool) : Option Bool :=
  (xs.mapM p).map fun results => results.count true == 1

/-- Evaluate the body once per element. A counterexample to all, or a
witness for exists, takes precedence over an error in another element. -/
def quantify (universal : Bool) (xs : List α) (p : α → Option Bool) : Option Bool :=
  let results := xs.map p
  if ∀ r ∈ results, r = some universal then some universal
  else if ∃ r ∈ results, r = some (!universal) then some (!universal)
  else none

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

/-- Receiver calls are distinct from `in`. Keep the byte and sequence
extensions, but a map has no such method. -/
class ContainsReceiver (ρ ι : Type) where
  contains? : ρ → ι → Option Bool
  affix? : Bool → ρ → ι → Option Bool := fun _ _ _ => none

instance : ContainsReceiver String String where
  contains? s t := some (contains s t)
  affix? first s t := some (if first then s.startsWith t else s.endsWith t)
instance : ContainsReceiver ByteArray ByteArray where
  contains? s t := some (contains s t)
  affix? first s t := some (if first then s.startsWith t else s.endsWith t)
instance (priority := low + 1) [ScalarInput α] [ScalarInput β] : ContainsReceiver α β where
  contains? a b := match ScalarInput.scalar a, ScalarInput.scalar b with
    | .text s, .text t => ContainsReceiver.contains? s t
    | .bytes s, .bytes t => ContainsReceiver.contains? s t
    | _, _ => none
  affix? first a b := match ScalarInput.scalar a, ScalarInput.scalar b with
    | .text s, .text t => ContainsReceiver.affix? first s t
    | .bytes s, .bytes t => ContainsReceiver.affix? first s t
    | _, _ => none
instance [CelEq ι α] [MapKeys ι] [MapKeys α] : ContainsReceiver (Array α) ι where contains? := InMembership.search?
instance [CelEq ι α] [MapKeys ι] [MapKeys α] : ContainsReceiver (List α) ι where contains? := InMembership.search?
instance [ContainsReceiver ρ ι] : ContainsReceiver (Option ρ) ι where
  contains? xs i := xs.bind (ContainsReceiver.contains? · i)
  affix? first xs i := xs.bind (ContainsReceiver.affix? first · i)
instance (priority := low) : ContainsReceiver ρ ι where contains? _ _ := none

/-- Require a specific argument domain without applying a CEL conversion. -/
class Argument (α β : Type) where
  get? : α → Option β

instance : Argument α α := ⟨some⟩
instance [Argument α β] : Argument (Option α) β := ⟨(·.bind Argument.get?)⟩
instance (priority := low) : Argument α β := ⟨fun _ => none⟩

-- An overload argument has to match its tag exactly. In particular a
-- numeric string can be converted by int(), but cannot be added to an int.
instance (priority := low + 1) [ScalarInput α] : Argument α Int64 where
  get? a := do match ← ScalarInput.checked? a with
    | .number (.signed n) => some (Int64.ofInt n) | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α UInt64 where
  get? a := do match ← ScalarInput.checked? a with
    | .number (.unsigned n) => some (UInt64.ofNat n) | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α Float where
  get? a := match ScalarInput.scalar a with
    | .number (.double bits) => some (Float.ofBits bits) | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α String where
  get? a := match ScalarInput.scalar a with | .text s => some s | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α Bool where
  get? a := match ScalarInput.scalar a with | .flag b => some b | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α ByteArray where
  get? a := match ScalarInput.scalar a with | .bytes b => some b | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α Timestamp where
  get? a := do match ← ScalarInput.checked? a with
    | .timestamp n => some (google.protobuf.Timestamp.ofTotalNanos n) | _ => none
instance (priority := low + 1) [ScalarInput α] : Argument α Duration where
  get? a := do match ← ScalarInput.checked? a with
    | .duration n => some (google.protobuf.Duration.ofTotalNanos n) | _ => none

class Sized (α : Type) where
  length? : α → Option Nat

instance : Sized String := ⟨some ∘ String.length⟩
instance : Sized ByteArray := ⟨some ∘ ByteArray.size⟩
instance : Sized (Array α) := ⟨some ∘ Array.size⟩
instance : Sized (List α) := ⟨some ∘ List.length⟩
instance [BEq κ] [Hashable κ] [MapKeys (Std.HashMap κ α)] : Sized (Std.HashMap κ α) where
  length? m := do
    guard (MapKeys.valid m)
    return m.size
instance [Sized α] : Sized (Option α) := ⟨(·.bind Sized.length?)⟩
instance (priority := low + 1) [ScalarInput α] : Sized α where
  length? a := match ScalarInput.scalar a with
    | .text s => some s.length | .bytes b => some b.size | _ => none
instance (priority := low) : Sized α := ⟨fun _ => none⟩

theorem mapLength_checked {κ α : Type} [BEq κ] [Hashable κ] [MapKeys (Std.HashMap κ α)]
    (m : Std.HashMap κ α) :
    Sized.length? m = if MapKeys.valid m then some m.size else none := by
  simp only [Sized.length?]
  cases MapKeys.valid m <;> rfl

def size? [Sized α] (x : α) : Option Int64 := do
  let n ← Sized.length? x
  guard (n < 2^63)
  return Int64.ofNat n

class Distinct (α : Type) where
  unique? : α → Option Bool

instance [CelEq α α] [MapKeys α] : Distinct (List α) where
  unique? xs := do
    guard (MapKeys.valid xs)
    return decide (uniqueBy CelEq.compareValid xs)
instance [CelEq α α] [MapKeys α] : Distinct (Array α) := ⟨fun xs => Distinct.unique? xs.toList⟩
instance [Distinct α] : Distinct (Option α) := ⟨(·.bind Distinct.unique?)⟩
instance (priority := low) : Distinct α := ⟨fun _ => none⟩

theorem Distinct.unique_invalid [CelEq α α] [MapKeys α] (xs : Array α) (x : α)
    (mem : x ∈ xs) (bad : MapKeys.valid x = false) :
    Distinct.unique? xs = none := by
  have invalid : MapKeys.valid xs.toList = false := by
    change ((MapKeys.check? (α := α)).map (fun f ys => List.all ys f)).all (· xs.toList) = false
    cases h : MapKeys.check? (α := α) <;> simp [MapKeys.valid, h] at bad ⊢
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact ⟨i, hi, bad⟩
  change Distinct.unique? xs.toList = none
  simp [Distinct.unique?, invalid, guard]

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

/-- Both conversions to bytes are total. The operand determines whether
to encode Unicode text or preserve the existing octets. -/
class ToBytes (α : Type) where
  toBytes : α → ByteArray

instance : ToBytes String := ⟨String.toUTF8⟩
instance : ToBytes ByteArray := ⟨id⟩

/-- A standalone conversion dispatches on the actual promoted operand. -/
class Conversion (α β : Type) where
  convert? : α → Option β

-- Keep the selected overload and its definedness in one computation.
-- A missing dynamic overload fails even if a null test drops the result.
instance (priority := low) : Conversion α β := ⟨fun _ => none⟩
instance [ToInt α] [IntConversionOk α] : Conversion α Int64 :=
  ⟨fun x => if toIntOk x then some (toInt x) else none⟩
instance [ToUInt α] [UIntConversionOk α] : Conversion α UInt64 :=
  ⟨fun x => if toUIntOk x then some (toUInt x) else none⟩
instance [ToDouble α] [DoubleConversionOk α] : Conversion α Float :=
  ⟨fun x => if toDoubleOk x then some (toDouble x) else none⟩
instance [ToBool α] [BoolConversionOk α] : Conversion α Bool :=
  ⟨fun x => if toBoolOk x then some (toBool x) else none⟩
instance [StringConversion α] : Conversion α String :=
  ⟨fun x => if toStringOk x then some (toString x) else none⟩
instance [ToBytes α] : Conversion α ByteArray := ⟨some ∘ ToBytes.toBytes⟩
instance : Conversion String Timestamp := ⟨Timestamp.parse?⟩
instance : Conversion String Duration := ⟨Duration.parse?⟩
instance : Conversion Timestamp Timestamp := ⟨some⟩
instance : Conversion Duration Duration := ⟨some ∘ google.protobuf.Duration.asCEL⟩
instance : Conversion Timestamp Int64 := ⟨fun t => some t.seconds⟩
-- CEL-Go adapts a protobuf duration through durationpb.AsDuration().
-- Saturate the exact total once, after combining seconds and nanos.
instance : Conversion Duration Int64 := ⟨fun d => some d.celNanos⟩
instance : Conversion Timestamp String := ⟨some ∘ Timestamp.format⟩
instance : Conversion Duration String := ⟨some ∘ Duration.format⟩
instance : Conversion Int64 Timestamp where
  convert? seconds :=
    let t := Timestamp.mk seconds 0
    if t.valid then some t else none

/-- A heterogeneous literal retains the CEL domain of each element.
Delegate to the same checked conversions as a homogeneous literal. -/
instance [Conversion Int64 β] [Conversion UInt64 β] [Conversion Float β]
    [Conversion String β] [Conversion Bool β] [Conversion ByteArray β]
    [Conversion Timestamp β] [Conversion Duration β] : Conversion Scalar β where
  convert? a := do
    match ← ScalarInput.checked? a with
    | .null => none
    | .number (.signed n) => Conversion.convert? (Int64.ofInt n)
    | .number (.unsigned n) => Conversion.convert? (UInt64.ofNat n)
    | .number (.double bits) => Conversion.convert? (Float.ofBits bits)
    | .text s => Conversion.convert? s
    | .flag b => Conversion.convert? b
    | .bytes b => Conversion.convert? b
    | .timestamp n => Conversion.convert? (google.protobuf.Timestamp.ofTotalNanos n)
    | .duration n => Conversion.convert? (google.protobuf.Duration.ofTotalNanos n)

instance [Conversion Scalar β] : Conversion LiteralKey β :=
  ⟨Conversion.convert? ∘ ScalarInput.scalar⟩
instance [Conversion α β] : Conversion (Option α) β := ⟨(·.bind Conversion.convert?)⟩

instance : StringConversion Scalar where
  value x := (Conversion.convert? (β := String) x).getD ""
  valid x := (Conversion.convert? (β := String) x).isSome
instance : StringConversion LiteralKey where
  value x := toString (ScalarInput.scalar x)
  valid x := (ScalarInput.scalar x).representable

/-- The single-argument prefix overload takes either the IP version
or the strictness flag. The two-argument form is unambiguous. -/
class PrefixArg (α : Type) where
  check : String → α → Bool

instance : PrefixArg Bool := ⟨fun s strict => Format.isIpPrefix s 0 strict⟩
instance : PrefixArg Int64 := ⟨fun s version => Format.isIpPrefix s version.toInt⟩

def prefix? [Argument α Int64] [Argument α Bool] (s : String) (arg : α) : Option Bool :=
  (Argument.get? (β := Int64) arg).map (PrefixArg.check s) <|>
  (Argument.get? (β := Bool) arg).map (PrefixArg.check s)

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

The `Int32`/`UInt32` instances check the narrower storage range. Typed
arithmetic widens before checking the guard, including batch iterators
whose width Lean resolves through `Operand.promote`. `Nat` (the type of
`size()` results) cannot overflow in Lean, but its subtraction truncates
at zero where CEL goes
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

-- A batch iterator can turn out to be an unsigned map key. CEL has no
-- unsigned negation overload, so the operation errors for every input.
instance : NegOk UInt64 where
  negOk _ := false

instance : HomArithOk Int32 where
  addOk a b := int32Range (a.toInt + b.toInt)
  subOk a b := int32Range (a.toInt - b.toInt)
  mulOk a b := int32Range (a.toInt * b.toInt)
  divOk a b := b != 0 && !(a == Int32.minValue && b == -1)
  modOk a b := b != 0 && !(a == Int32.minValue && b == -1)

instance : NegOk Int32 where
  negOk a := int32Range (-a.toInt)

-- Keep the tested operand symbolic. With a large literal on the right,
-- reducing a Nat sum or product under a binder can take billions of kernel
-- steps. The budget and quotient tests are proved in Cel.IntegerLaws.
instance : HomArithOk UInt64 where
  addOk a b := decide (a.toNat < 2 ^ 64 - b.toNat)
  subOk a b := decide (b ≤ a)
  mulOk a b := a.toNat == 0 || decide (b.toNat ≤ (2 ^ 64 - 1) / a.toNat)
  divOk _ b := b != 0
  modOk _ b := b != 0

instance : HomArithOk UInt32 where
  addOk a b := decide (a.toNat < 2 ^ 32 - b.toNat)
  subOk a b := decide (b ≤ a)
  mulOk a b := a.toNat == 0 || decide (b.toNat ≤ (2 ^ 32 - 1) / a.toNat)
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

/-- A dynamic operation needs both an overload and its range check.
For example String has concatenation, but no subtraction. -/
inductive Operator where | add | sub | mul | div | mod

class Arithmetic (op : Operator) (α β : Type) (γ : outParam Type) where
  eval? : α → β → Option γ

-- An Array Empty can only be empty. It needs no provisional element
-- type, and is an identity precisely when the other operand is a list.
instance : Arithmetic .add (Array α) (Array Empty) (Array α) := ⟨fun xs _ => some xs⟩
instance : Arithmetic .add (Array Empty) (Array α) (Array α) := ⟨fun _ ys => some ys⟩

-- Prefer ordinary concatenation for a common carrier. Otherwise reconcile
-- both sides just like literal siblings, preserving null at every depth.
instance (priority := low + 1) [LiteralElement α γ] [LiteralElement β γ] :
    Arithmetic .add (Array α) (Array β) (Array γ) :=
  ⟨fun xs ys => do return (← xs.mapM LiteralElement.pack?) ++ (← ys.mapM LiteralElement.pack?)⟩

instance [ArithOk α β] [HAdd α β γ] : Arithmetic .add α β γ :=
  ⟨fun a b => if addOk a b then some (a + b) else none⟩
instance [ArithOk α β] [HSub α β γ] : Arithmetic .sub α β γ :=
  ⟨fun a b => if subOk a b then some (a - b) else none⟩
instance [ArithOk α β] [HMul α β γ] : Arithmetic .mul α β γ :=
  ⟨fun a b => if mulOk a b then some (a * b) else none⟩
instance [ArithOk α β] [HDiv α β γ] : Arithmetic .div α β γ :=
  ⟨fun a b => if divOk a b then some (a / b) else none⟩
instance [ArithOk α β] [HMod α β γ] : Arithmetic .mod α β γ :=
  ⟨fun a b => if modOk a b then some (a % b) else none⟩
instance [Arithmetic op α β γ] : Arithmetic op (Option α) β γ :=
  ⟨fun a b => a.bind (Arithmetic.eval? (op := op) · b)⟩
instance [Arithmetic op α β γ] : Arithmetic op α (Option β) γ :=
  ⟨fun a b => b.bind (Arithmetic.eval? (op := op) a)⟩
instance (priority := low) : Arithmetic op α β α := ⟨fun _ _ => none⟩

/-- A nested empty literal such as `[{}]` needs its peer's element type
before selecting the overload. Require an actual array, including under
optional storage, before concatenating in the original operand order. -/
def Arithmetic.appendLiteral? [Iteration ρ α] [Argument ρ (Array α)]
    (first : Bool) (items : ρ) (literal : Array α) : Option (Array α) := do
  let xs ← Argument.get? (β := Array α) items
  if first then eval? (op := .add) literal xs else eval? (op := .add) xs literal

-- Dispatch a tagged pair through the native operation and its overflow
-- guard. A timestamp subtraction can have a different result domain.
def Scalar.arith (op : Operator) (x : α) (y : β)
    [Arithmetic .add α β a] [ScalarInput a] [Arithmetic .sub α β s] [ScalarInput s]
    [Arithmetic .mul α β m] [ScalarInput m] [Arithmetic .div α β d] [ScalarInput d]
    [Arithmetic .mod α β r] [ScalarInput r] : Option Scalar :=
  match op with
  | .add => (Arithmetic.eval? (op := .add) x y).map ScalarInput.scalar
  | .sub => (Arithmetic.eval? (op := .sub) x y).map ScalarInput.scalar
  | .mul => (Arithmetic.eval? (op := .mul) x y).map ScalarInput.scalar
  | .div => (Arithmetic.eval? (op := .div) x y).map ScalarInput.scalar
  | .mod => (Arithmetic.eval? (op := .mod) x y).map ScalarInput.scalar

open google.protobuf in
instance (priority := low + 1) [ScalarInput α] [ScalarInput β] : Arithmetic op α β Scalar where
  eval? x y := do
    match ← ScalarInput.checked? x, ← ScalarInput.checked? y with
    | .number (.signed a), .number (.signed b) => Scalar.arith op (Int64.ofInt a) (Int64.ofInt b)
    | .number (.unsigned a), .number (.unsigned b) => Scalar.arith op (UInt64.ofNat a) (UInt64.ofNat b)
    | .number (.double a), .number (.double b) => Scalar.arith op (Float.ofBits a) (Float.ofBits b)
    | .text a, .text b => Scalar.arith op a b
    | .bytes a, .bytes b => Scalar.arith op a b
    | .timestamp a, .timestamp b => Scalar.arith op (Timestamp.ofTotalNanos a) (Timestamp.ofTotalNanos b)
    | .timestamp a, .duration b => Scalar.arith op (Timestamp.ofTotalNanos a) (Duration.ofTotalNanos b)
    | .duration a, .timestamp b => Scalar.arith op (Duration.ofTotalNanos a) (Timestamp.ofTotalNanos b)
    | .duration a, .duration b => Scalar.arith op (Duration.ofTotalNanos a) (Duration.ofTotalNanos b)
    | _, _ => none

class Negation (α : Type) where
  neg? : α → Option α

instance [NegOk α] [Neg α] : Negation α := ⟨fun x => if negOk x then some (-x) else none⟩
instance : Negation Scalar where
  neg? a := do
    match ← ScalarInput.checked? a with
    | .number (.signed n) => (Negation.neg? (Int64.ofInt n)).map ScalarInput.scalar
    | .number (.double b) => (Negation.neg? (Float.ofBits b)).map ScalarInput.scalar
    | .duration n => (Negation.neg? (google.protobuf.Duration.ofTotalNanos n)).map ScalarInput.scalar
    | _ => none
instance : Negation LiteralKey where
  neg? k := (Negation.neg? (ScalarInput.scalar k)).bind LiteralKey.of?
instance [Negation α] : Negation (Option α) := ⟨fun x => some <$> x.bind Negation.neg?⟩
instance (priority := low) : Negation α := ⟨fun _ => none⟩

-- Expose the very same checks to callers of the guard-only API. The
-- tagged overload checks both input domains before checking the result.
@[instance_reducible] def Scalar.guards [ScalarInput α] : HomArithOk α where
  addOk a b := (Arithmetic.eval? (op := .add) a b).isSome
  subOk a b := (Arithmetic.eval? (op := .sub) a b).isSome
  mulOk a b := (Arithmetic.eval? (op := .mul) a b).isSome
  divOk a b := (Arithmetic.eval? (op := .div) a b).isSome
  modOk a b := (Arithmetic.eval? (op := .mod) a b).isSome

instance : HomArithOk Scalar := Scalar.guards
instance : HomArithOk LiteralKey := Scalar.guards
instance : NegOk Scalar := ⟨fun x => (Negation.neg? x).isSome⟩
instance : NegOk LiteralKey := ⟨fun x => (Negation.neg? x).isSome⟩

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
