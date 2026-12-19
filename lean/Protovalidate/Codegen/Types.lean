module

public import Protovalidate.Codegen.Source

namespace Protovalidate.Codegen.CEL

open Cel.Source

/-- Storage types, before numeric promotion. A hole denotes an empty literal.
An unknown value is never allowed to fill a hole in a checked conditional. -/
public inductive Ty where
  | unknown | hole (index : Nat := 0) | null | bool | string | bytes | timestamp | duration
  | i32 | i64 | u32 | u64 | f32 | f64
  | enum (name : String)
  /-- Preserve the Lean identifier for nominal message types. A standalone
  parameterized type keeps its entire source term instead. -/
  | msg (name : String) (decl : Option Lean.Name := none)
  /-- A descriptor-free field path, with no printable Lean type. -/
  | path (name : String)
  | option (value : Ty)
  | seq (elem : Ty) (isList : Bool := false)
  | map (key value : Ty)
  /-- A batch iterator constrained only by overloaded operations. The
  actual Lean key supplies both the domain and the storage width. -/
  | operand
  /-- Batch scalars that retain their CEL domain at runtime. -/
  | tagged
  /-- A lone [*] describes indexed values. A key inferred from usage
  constrains checking but only Lean knows the actual iterator type. -/
  | hinted (value : Ty) (path : String) (key : Ty)
  deriving BEq, Inhabited

namespace Ty

public def sparse (v : Ty) (path := "") : Ty := .hinted v path .unknown

public def nominal (name : String) : Ty := .msg name (some name.toName)

public def label : Ty → String
  | .hole _ => "_" | .unknown => "unknown" | .operand => "iterator"
  | .tagged => "Cel.Scalar"
  | .null => "_root_.Cel.Source.Compiler.NullValue"
  | .bool => "Bool" | .string => "String" | .bytes => "ByteArray"
  | .timestamp => "Cel.Timestamp" | .duration => "Cel.Duration"
  | .i32 => "Int32" | .i64 => "Int64" | .u32 => "UInt32" | .u64 => "UInt64"
  | .f32 => "Float32" | .f64 => "Float"
  | .enum name | .msg name _ | .path name => name
  | .seq el false => s!"Array ({label el})"
  | .seq el true => s!"List ({label el})"
  | .map k v => s!"Std.HashMap ({label k}) ({label v})"
  | .option v => s!"Option ({label v})"
  | .hinted v .. => s!"collection ({label v})"

public instance : ToString Ty := ⟨label⟩

/-- Exact Lean declarations shared by descriptor elaboration and batch types.
Lowercase protobuf kind aliases belong to the CLI flags. -/
public def scalar? : Lean.Name → Option Ty
  | `Int32 => some .i32
  | `Int64 => some .i64
  | `UInt32 => some .u32
  | `UInt64 => some .u64
  | `Float32 => some .f32
  | `Float => some .f64
  | `String => some .string
  | `Bool => some .bool
  | `ByteArray => some .bytes
  | `Cel.Timestamp | `google.protobuf.Timestamp => some .timestamp
  | `Cel.Duration | `google.protobuf.Duration => some .duration
  | _ => none

public def fromKind? : String → Option Ty
  | "int32" | "sfixed32" | "sint32" => some .i32
  | "int64" | "sfixed64" | "sint64" => some .i64
  | "uint32" | "fixed32" => some .u32
  | "uint64" | "fixed64" => some .u64
  | "float" => some .f32
  | "double" => some .f64
  | "enum" => some (.enum "_")
  | "string" => some .string
  | "bool" => some .bool
  | "bytes" => some .bytes
  | "timestamp" => some .timestamp
  | "duration" => some .duration
  | name => scalar? name.toName

public def literal : Literal → Ty
  | .null => .null | .string _ => .string | .bytes _ => .bytes | .boolean _ => .bool
  | .double _ => .f64 | .signed _ => .i64 | .unsigned _ => .u64

public def wide : Ty → Ty
  | .i32 | .enum _ => .i64
  | .u32 => .u64
  | .f32 => .f64
  | t => t

public def promoted : Ty → Ty
  | .seq el _ => .seq (promoted el)
  | .map k v => .map k.wide (promoted v)
  | .option t => .option t.promoted
  | t => t.wide

public def numeric (t : Ty) : Bool := t.wide matches .i64 | .u64 | .f64
public def integral (t : Ty) : Bool := t.wide matches .i64 | .u64
public def scalar (t : Ty) : Bool :=
  t.numeric || (t matches .bool | .string | .bytes | .timestamp | .duration | .null | .tagged)
-- Cel.Scalar has its own null tag. Optional scalar leaves can use it,
-- but a collection or a message still needs its own carrier.
public def taggable : Ty → Bool
  | .option t => t.taggable
  | t => t.scalar || t == .operand || t == .unknown
public def key (t : Ty) : Bool := t.integral || t == .string || t == .bool
-- Batch operands that can carry either CEL null or a live value need
-- overload selection on the actual value, even at the input boundary.
public def runtime (t : Ty) : Bool := t matches .operand | .tagged | .option _
public def ordered (t : Ty) : Bool :=
  t.runtime || t.numeric || (t matches .bytes | .string | .bool | .timestamp | .duration)
-- A collection element can itself be a list or a map. Such values can
-- never represent CEL null, even though they do not support ordering.
public def nonNull (t : Ty) : Bool := (t.ordered && !t.runtime) || (t matches .seq .. | .map .. | .hinted .. | .msg ..)
/-- A live field supplies its own type, including the payload of a bare
option hint. An erased expression cannot. Holes are solved independently. -/
public def resolved (t : Ty) (contextual := true) : Bool := match t with
  | .unknown => false
  | .hinted t .. => contextual && t.resolved
  | .path .. | .operand => contextual
  | .option t => contextual || t.resolved false
  | .seq t _ => t.resolved contextual
  | .map k v => k.resolved contextual && v.resolved contextual
  | _ => true

public def element : Ty → Ty
  | .seq t _ | .map _ t | .hinted t .. => t
  | _ => .unknown

-- Project enum values at the known collection boundary. Once an iterator
-- is bound, even a nested enum hint might describe an unrelated map value.
public def enumView : Ty → Ty
  | .enum _ => .i32
  | .option t => .option t.enumView
  | .hinted t p k => .hinted t.enumView p k
  | .map k t => .map k t.enumView
  | .seq t l => .seq t.enumView l
  | t => t

public def iterator : Ty → Ty
  | .map k _ => k
  -- A possible array element helps check field paths and overloads.
  -- Sparse operations use the actual Lean type of the bound operand.
  | .hinted v _ .unknown => v.enumView
  | .hinted _ _ k => k
  | t => t.element

-- Sequence evidence applies at the corresponding depth only. In
-- [m] == [n] the outer lists say nothing about m and n's containers.
public def compared : Ty → Ty → Ty
  | .hinted t .., .seq u _ => .seq (compared t u)
  | .seq t l, .seq u _ | .seq t l, .hinted u .. => .seq (compared t u) l
  | .map k t, .map _ u | .map k t, .hinted u .. => .map k (compared t u)
  | a,_ => a
termination_by structural a _ => a

-- Concatenation proves only the outer container is a sequence.
public def asSequence (a : Ty) (other : Ty := .unknown) : Ty :=
  let seq := match a with | .hinted t .. => Ty.seq t | _ => a
  seq.compared other

public def hasHint : Ty → Bool
  | .hinted .. => true
  | .seq t _ => t.hasHint
  | .map k t => k.hasHint || t.hasHint
  | t => t.runtime

/-- Siblings need the same tagged values and literal key representation.
Unlike a [*] hint, these carriers are fixed by the literal itself. -/
public def packed : Ty → Bool
  | .tagged | .operand | .map .operand _ => true
  | .map _ t | .seq t _ | .hinted t .. | .option t => t.packed
  | _ => false

-- Only these native keys are admissible by construction. A non-native
-- storage type supplies no evidence for an empty literal's key carrier.
public def nativeKey : Ty → Bool
  | .i32 | .i64 | .u32 | .u64 | .bool | .string => true
  | _ => false

-- Batch inputs can hide nullable values and IEEE numbers in records.
-- Apply CEL equality at every depth, including literal list and map values.
public def needsBatchEq : Ty → Bool
  | .option .. | .msg .. | .path .. | .unknown | .duration => true
  | .seq t _ => t.needsBatchEq
  | .map k t => !k.nativeKey || t.needsBatchEq
  | _ => false

-- A collection-valued needle cannot be a protobuf map key. In this
-- position even a lone [*] therefore identifies the element of a sequence.
public def memberType (xs needle : Ty) : Ty :=
  let elem := if needle matches .seq .. | .map .. then xs.element else xs.iterator
  elem.compared needle

public def unify (a b : Ty) (mixed := false) : Except String Ty := do
  if a == .hole then return b
  if b == .hole then return a
  if a == b then return a
  -- A dynamic literal may pack differing scalar leaves at any depth.
  -- Pass that permission down to values. Map keys have a separate,
  -- more restrictive packed representation.
  if (mixed || a.runtime || b.runtime) && a.taggable && b.taggable then return .tagged
  match a,b with
  | .option x, .option y => return .option (← unify x y mixed)
  -- Packing a container already adds its optional storage. Compare
  -- the shapes beneath any wrappers on the other operand.
  | .option x, y | x, .option y =>
    unless mixed || x.packed || y.packed do throw s!"incompatible carriers {a} and {b}"
    return ← unify x y mixed
  -- An empty map can share the other operand's storage exactly.
  | .hinted .., .map .hole _ => return a
  | .map .hole _, .hinted .. => return b
  -- A literal sibling supplies the shape of an indexed value. Its leaves
  -- share CEL widths, independently of the enclosing iterator's key.
  | .hinted x _ k, .hinted y _ l =>
    return .hinted (← unify x y mixed).promoted "" (if k == l then k else .unknown)
  | .hinted x .., .seq y _ | .seq x _, .hinted y .. => return .seq (← unify x y mixed).promoted
  | .hinted x .., .map k y | .map k x, .hinted y .. => return .map k.wide (← unify x y mixed).promoted
  | .seq x _, .seq y _ => return .seq (← unify x y mixed)
  | .map x z, .map y w =>
    -- Different admissible key types can share LiteralKey across maps.
    -- This never admits an invalid literal key or a tagged scalar as a key.
    let k ← if x == .operand || y == .operand || (mixed && x.key && y.key && x.wide != y.wide)
      then pure .operand else unify x y false
    return .map k (← unify z w mixed)
  | _,_ =>
    if a.wide == b.wide then return a.wide
    throw s!"incompatible carriers {a} and {b}"
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf <;> omega

-- Parentheses may enclose a constructor or a partial application of it.
private def application : Nat → Lean.Syntax → List Lean.Syntax → Lean.Name × List Lean.Syntax
  | 0,t,args => (t.getId,args)
  | n+1,t,args =>
    if t.isOfKind `Lean.Parser.Term.paren then application n t[1] args
    else if t.isOfKind `Lean.Parser.Term.app then application n t[0] (t[1].getArgs.toList ++ args)
    else if t.isOfKind `«term_×_» then (`Prod,t[0] :: t[2] :: args)
    else (t.getId,args)

/-- Read the collection spine of a parsed Lean type. Preserve the full
spelling of other types, including notation and escaped identifiers. -/
private def carrier : Nat → Lean.Syntax → Except String Ty
  | 0,_ => .error "missing Lean type"
  | n+1,t => do
    if t.isOfKind `Lean.Parser.Term.paren then return ← carrier n t[1]
    if t.isIdent then
      if let some scalar := scalar? t.getId then return scalar
    let (head,args) := application n t []
    match head,args with
    -- These batch runtime types are also legal explicit input carriers.
    -- They are not protobuf declarations or command-line kind aliases.
    | `Cel.Scalar,[] => return .tagged
    | `Cel.LiteralKey,[] => return .operand
    | `Cel.NullValue,[] | `Cel.Source.Compiler.NullValue,[] => return .null
    | `Array,[x] => return .seq (← carrier n x)
    | `List,[x] => return .seq (← carrier n x) true
    | `Option,[x] => return .option (← carrier n x)
    | `Std.HashMap,[k,v] =>
      -- A nominal key can be an alias for LiteralKey. Defer its domain
      -- to Lean instead of assuming an unchecked native key.
      let key ← carrier n k
      return .map (if key matches .msg .. then .operand else key) (← carrier n v)
    | `Array,[] | `List,[] | `Option,[] | `Std.HashMap,[] | `Std.HashMap,[_] =>
      throw "missing Lean type argument"
    | _,_ =>
      let some s := t.getSubstring? false false | throw "missing Lean type"
      return .msg s.toString (if t.isIdent then some t.getId else none)

private def overrideLeaf (dom : Ty) : Ty → Ty
  | .option t => .option (overrideLeaf dom t)
  | .seq t l => .seq (overrideLeaf dom t) l
  | .map k v => .map k (overrideLeaf dom v)
  | .msg name _ => if dom matches .enum _ then .enum name else dom
  | _ => dom

public def ofLean (type : Lean.Syntax) (dom : Option Ty := none) : Except String Ty := do
  let some s := type.getSubstring? false false | throw "missing Lean type"
  let ty ← carrier (s.bsize + 1) type
  return dom.elim ty (overrideLeaf · ty)

/-- Product projections can expose a container even with only a [*] hint.
The hint still governs the indexed value and does not fix iterator width. -/
public def projection? (type : Lean.Syntax) (path : List String) : Option Ty := do
  let mut t := type
  for field in path do
    let some s := t.getSubstring? false false | none
    let (head,args) := application (s.bsize + 1) t []
    let [a,b] := args | none
    guard (head == `Prod || head == `_root_.Prod)
    t ← match field with
      | "fst" => some a
      | "snd" => some b
      | _ => none
  (ofLean t).toOption

end Ty

public structure Field where
  ty : Ty
  /-- Name of the actual field in the base message, after sanitizing. -/
  name : String
  optional : Bool := false
  oneof : Option String := none
  soleArm : Bool := false
  implicitPresence : Bool := false
  /-- A known map rules out sequence-only methods even with a [*] hint. -/
  declaredMap : Bool := false
  /-- The protobuf generator supplies reducible structure field defaults. -/
  protobuf : Bool := false
  deriving Inhabited

public structure Context where
  root : Ty := .unknown
  field : String → String → Except String Field := fun _ name => .ok {ty := .unknown, name}
  qualifiedOnly : Bool := false
  clock : Bool := false
  closed : Bool := false
  /-- A batch predicate can iterate over the keys of the supplied Lean map.
  Certificates require a source-level enumeration for ordered operations. -/
  batch : Bool := false

/-- One tree serves all backends. Arguments follow the original CEL order,
with receivers first and key/value pairs interleaved. -/
public inductive Checked where
  | node (source : Expr) (ty : Ty) (args : List Checked)
      (field : Option Field := none) (direct : Bool := false) (sparse : Bool := false)
      (fromField : Bool := false)

namespace Checked

public def source : Checked → Expr | .node s .. => s
public def ty : Checked → Ty | .node _ t .. => t
public def args : Checked → List Checked | .node _ _ xs .. => xs
public def field : Checked → Option Field | .node _ _ _ f .. => f
public def direct : Checked → Bool | .node _ _ _ _ b .. => b

-- A batch hint fixes the CEL domain, but an ordinary Lean projection may
-- still store an Option. Keep this separate from overload and width inference.
public def fromField : Checked → Bool | .node _ _ _ _ _ _ b => b

-- Literal collections and transforms can preserve optional values or
-- tag them alongside plain scalars, independently of their CEL domain.
public def composedField (x : Checked) : Bool := x.fromField && !x.direct

public def isDyn (x : Checked) := x.source matches .call "dyn" ..

-- On success, these derived sequences also contain no values. Lowering
-- must still retain all guards of the operand and its receiver.
public def empty : Checked → Bool
  | .node (.call "dyn" ..) _ [x] .. => x.empty
  | .node (.call "map" ..) _ (x::_) .. | .node (.call "filter" ..) _ (x::_) .. => x.empty
  | .node (.call "_+_" ..) (.seq ..) [x,y] .. => x.empty && y.empty
  | .node (.call "_?_:_" ..) _ [_,x,y] .. => x.empty && y.empty
  | .node s .. => s.emptyCollection

/-- Only a live operand supplies a Lean carrier. An empty map can inherit
an iterator slot from a sibling without supplying any actual keys. -/
public def sparse : Checked → Bool
  | x@(.node _ t _ _ _ b _) => b || t.runtime || ((t matches .map .operand _) && !x.empty)

public def sparseItems (x : Checked) := x.sparse || (x.ty matches .hinted ..)

-- A batch field without a hint gets its domain and storage width from
-- the Lean input, just like an iterator over a partially known container.
public def lateBound (x : Checked) (batch : Bool) := x.sparse || (batch && x.ty == .unknown)

-- The type of a mixed nullable conditional describes its non-null arm.
public def nullable : Checked → Bool
  | .node (.call "dyn" none _) _ [a] .. => nullable a
  | .node (.call "_?_:_" none _) _ [_,a,b] .. => nullable a || nullable b
  | .node _ ty .. => ty == .null

end Checked

public def requirements (x : Checked) (testOnly := false) : List String :=
  let .node original ty args .. := x
  -- A presence test reads a bit. Only the receiver is evaluated.
  let has := original matches .call "has" none _
  let nested := args.flatMap (fun arg => requirements arg has)
  let need := match original with
    | .call "double" _ _ =>
      if args.head?.any (fun a => !a.sparse && a.ty.numeric) then [] else ["FloatingParsing"]
    | .call "string" _ _ =>
      if args.head?.any (fun a => a.sparse || a.ty.wide == .f64) then ["FloatingText"] else []
    | .call "isNan" .. | .call "isInf" .. => ["FloatingClassification"]
    | .call "timestamp" .. | .call "duration" .. =>
      if args.head?.any (fun a => !a.sparse && a.ty == ty) then [] else ["TimeParsing"]
    | .call op .. =>
      if ["isIp","isIpPrefix","isHostAndPort","isEmail","isHostname","isUri",
          "isUriRef","matches"].contains op then ["Recognizes"] else []
    | _ => []
  let rec floating : Ty → Bool
    | .seq a _ | .map _ a => floating a
    | t => t.wide == .f64
  (if !testOnly && floating ty then ["Floating"] else []) ++ need ++ nested
termination_by sizeOf x

end Protovalidate.Codegen.CEL
