module

public import Protovalidate.Codegen.CelCheck
public import Protobuf.Codegen.Names

/-! Printing is confined to the final boundary. The proof backend uses the
same typed tree and carrier conversions. No tactic is stored in a term. -/

namespace Protovalidate.Codegen.CEL

public inductive Form where | prop | bool | term
  deriving BEq, Inhabited

public def Form.label : Form → String
  | .prop => "prop" | .bool => "bool" | .term => "term"

/-- Use the base generator's token set plus the identifiers reserved in
the validator and proof dialect. -/
public def ident (name : String) :=
  if ["lemma","module","prelude","rec","this"].contains name then "«" ++ name ++ "»"
  else Protobuf.Codegen.quotePart name

/-- Unqualified constants and namespaces used by emitted predicates.
Reserve them in dependent structures as well as in CEL binders. -/
public def predicateNames := ["_","_root_","True","False","Cel","none","some","true","false","decide",
  "Std","Int","Nat","Array","Int32","Int64","UInt32","UInt64","Float","Float32","ByteArray","Bool",
  "Option","String","UInt8","Subtype","Prod","List","HashMap","Decidable","Protovalidate"]

public def qualified (parts : List String) := ".".intercalate (parts.map ident)

/-- Substitutions can contain projections, matches and quoted identifiers.
Reserve each possible CEL name for both comprehensions and guard proofs. -/
public def identifiers (s : String) : List String :=
  (s.splitToList (fun c => !c.isAlphanum && c != '_')).filter (!·.isEmpty)

public def fresh (used : List String) (name : String) : String := Id.run do
  if !used.contains name then return name
  for i in [1:used.length+1] do
    let candidate := s!"{name}_{i}"
    if !used.contains candidate then return candidate
  return s!"{name}_{used.length+1}"

public def protect (s : String) := "(" ++ s ++ ")"

public def floatText (bits : UInt64) : String :=
  "(Float.ofBits 0x" ++ hex bits.toNat 16 ++ ")"

public def bytesText (bytes : List UInt8) : String :=
  "(ByteArray.mk #[" ++ String.intercalate ", " (bytes.map fun b => "0x" ++ hex b.toNat 2) ++ "])"

/-- Lookups bind a proof. A shared guard accounts for a fallible value.
A bind consumes one Option computation in the scope of its result. -/
public inductive GuardKind where | check | lookup | shared | bind
  deriving BEq

public structure Guard where
  name : String
  test : String
  binding : Option (String × String) := none
  kind : GuardKind := .check

public def Guard.bind (g : Guard) (body : String) :=
  match g.binding with
  | some (v,term) => s!"let {v} := {term}; {body}"
  | none => body

public def Guard.close (guards : List Guard) (body : String) (fallback := "False") : String :=
  if guards.isEmpty then body else protect <|
    guards.foldr (fun g rest =>
      if g.kind == .bind then s!"{g.test}.bind (fun {g.name} => {rest})"
      else g.bind s!"if {g.name} : {g.test} then {rest} else {fallback}") body

/-- A guard is evaluated only after earlier guards. A failed guard produces
neither true nor false. Logical combinations can absorb an error on one
side, in which case `negative` describes successful false evaluation. -/
public structure Term where
  text : String
  /-- The carrier after lowering. In particular a Boolean CEL domain may
  be stored as a tagged value, even several collections deep. -/
  ty : Ty
  sort : Form := .term
  prec : Nat := 1024
  guards : List Guard := []
  negative : Option String := none
  /-- A shared three-way result for operands used as Boolean values. -/
  outcome : Option String := none
  /-- Strict Option (List α) computation, before conversion to a native array. -/
  sequence : Option String := none
  literal : Bool := false
  isSize : Bool := false
  /-- The concrete Lean carrier is supplied by the enclosing batch input. -/
  deferred : Bool := false
  fromField : Bool := false
  empty : Bool := false
  /-- Raw optional storage for a message receiver, before defaulting its value. -/
  receiver : Option String := none
  deriving Inhabited

namespace Term

-- Packed collections can have an Option at every level. Let the runtime
-- instances peel each receiver, even when its CEL domain is concrete.
public def runtime (p : Term) := p.deferred || p.fromField || p.ty.hasHint

/-- Canonical form of a stored value. LiteralElement.pack?
tags scalar leaves and normalizes map keys independently of values.
Lean resolves optional wrappers on the actual carrier at each use. -/
private def stored : Ty → Bool → Ty
  | .seq t _, pack => .seq (stored t pack)
  | .map k t, pack => .map (if pack then .operand else k) (stored t pack)
  | .hinted t path k, pack =>
    .hinted (stored t pack).promoted path (if pack && k != .unknown then .operand else k)
  | .option t, true =>
    let value := stored t true
    if value.packed then value else .option value
  | t, pack => if pack && (t.scalar || t == .operand || t == .unknown) then .tagged else t

/-- A common carrier for sibling values, chosen after lowering all of
them. A field hint never rules out optional storage in the Lean input. -/
public def commonStorage (domain : Ty) (values : List Term) : Ty :=
  let pack := domain.packed || values.any (·.ty.packed) ||
    (values.length > 1 && values.any (·.runtime))
  stored domain pack

public def paren (p : Term) (minimum : Nat := 1024) :=
  if p.prec < minimum then protect p.text else p.text

-- Total quantifiers may retain their explicit dual for standalone proofs.
public def total (p : Term) := p.guards.isEmpty && p.outcome.isNone

public def boolean (p : Term) := if p.sort == .prop then "decide " ++ p.paren else p.text

/-- A successful false result selects the else branch. An error selects neither. -/
public def asOption (p : Term) : String :=
  match p.outcome with
  | some e => e
  | none => Guard.close p.guards s!"some ({p.boolean})" "none"

public def hasBind (p : Term) := p.guards.any (·.kind == .bind)

private def require (p : Term) (result : Bool) (body : String) :=
  if p.hasBind then protect s!"{p.asOption} = some {result}"
  else Guard.close p.guards body

public def yes (p : Term) :=
  -- Supply a Boolean context before Lean can infer Prop for the result
  -- of a polymorphic traversal or a dependent lookup.
  let body := if p.sort == .bool && (p.runtime || p.guards.getLast?.any (·.kind == .lookup)) then
    p.paren 51 ++ " = true" else p.text
  p.require true body

/-- Keep dependent guard scopes intact when a lookup binds a witness. -/
public def defined (p : Term) : String :=
  match p.guards with
  | [⟨_,test,none,.check⟩] | [⟨_,test,none,.shared⟩] => test
  | gs => Guard.close gs "True"

public def no (p : Term) :=
  let neg := if p.runtime && p.sort == .bool then p.paren 51 ++ " = false" else "¬" ++ p.paren 40
  p.require false (p.negative.getD neg)

public def negated (p : Term) : Term :=
  { text := p.negative.getD ("¬" ++ p.paren 40), ty := .bool, sort := .prop
    prec := if p.negative.isSome then 5 else 40
    outcome := p.outcome.map fun s => s!"({s}.map Bool.not)"
    guards := p.guards, negative := if p.total then none else some p.text }

public def prop (s : String) (prec := 50) (gs : List Guard := []) : Term :=
  { text := s, prec, sort := .prop, ty := .bool, guards := gs }

public def ofOutcome (e : String) : Term :=
  { prop (e ++ " = some true") with negative := some (e ++ " = some false"), outcome := some e }

public def value (s : String) (t : Ty) (gs : List Guard := []) (prec := 1024) : Term :=
  { text := s, prec, ty := t, guards := gs, sort := if t == .bool then .bool else .term }

public def atWidth (p : Term) (typed := true) : String :=
  -- A dyn wrapper still leaves an integer literal's signedness known.
  -- Type it before dispatching on the actual Lean carrier.
  if p.literal && p.ty.integral && typed then s!"({p.text} : {p.ty.wide})"
  else if p.runtime && (p.ty matches .enum _) then
    s!"(Cel.EnumItems.project (outer := false) {p.paren} (fun e => e.toInt32.toInt64))"
  else if p.runtime then s!"(Cel.Operand.promote {p.paren})"
  else if p.isSize then s!"(Int64.ofNat {p.paren})"
  else match p.ty with
    | .i32 => p.paren ++ ".toInt64"
    | .u32 => p.paren ++ ".toUInt64"
    | .f32 => p.paren ++ ".toFloat"
    | .enum _ => p.paren ++ ".toInt32.toInt64"
    | _ => p.paren

public def number (p : Term) : String :=
  if p.runtime then s!"(Cel.NumericInput.value {p.paren})" else
  let ctor := if p.ty.wide == .f64 then "ofFloat" else
              if p.ty.wide == .u64 then "ofUInt64" else "ofInt64"
  s!"(Cel.Numeric.{ctor} {p.atWidth})"

/-- Rebuild only where a subcarrier changes. A map value and the iterator
over its keys are distinct even under nested list conversions. -/
public def convert (old new : Ty) (s : String) : String :=
  if old == new then s else
  match old,new with
  | _,.tagged => s!"(Cel.ScalarInput.scalar {s})"
  | .seq .hole _,_ | .map .hole .hole,_ => s
  | .seq a l,.seq b k =>
    let seq := s ++ if l == k then "" else if k then ".toList" else ".toArray"
    let converted := convert a b "v"
    if converted == "v" then seq else protect s!"{seq}.map (fun v => {converted})"
  | .map k v,.map l w =>
    if k == l then
      let inner := convert v w "v"
      if inner == "v" then s else protect s!"{s}.map (fun _ v => {inner})"
    else
    let pair := s!"({convert k l "pair.1"}, {convert v w "pair.2"})"
    protect s!"Std.HashMap.ofList ({s}.toList.map (fun pair => {pair}))"
  | _,_ => (value s old).atWidth
termination_by structural old

-- A stored enum projects to its protobuf number. Iterating over an
-- outer map reads only its keys, while a literal consumes its values.
public def projectEnums (p : Term) (iterate : Bool) : String :=
  if p.ty.enumView == p.ty then p.paren
  else s!"(Cel.EnumItems.project (outer := {iterate}) {p.paren} (fun e => e.toInt32))"

/-- Packing consumes an Option result in the same scope as the source
value. A failed key conversion cannot supply a nullable element. -/
public def pack (p : Term) (ty : Ty) : String :=
  let v := if ty == .tagged then p.atWidth else s!"(Cel.Operand.promote {p.projectEnums false})"
  s!"(Cel.LiteralElement.pack? {v})"

-- Ordinary homogeneous storage conversions are total.
public def castTo (p : Term) (ty : Ty) : String :=
  if p.runtime && (p.ty matches .seq .. | .hinted .. | .map ..) then
    s!"(Cel.Operand.promote {p.projectEnums false})"
  else if p.runtime || p.ty.numeric || p.isSize then p.atWidth
  else convert p.ty ty p.paren

private def compareArrays (t : Ty) (cmp : String) : String :=
  match t with
  | .seq a _ => s!"(fun xs ys => Array.isEqv xs ys {compareArrays a cmp})"
  | _ => cmp

private def numericArray (t : Ty) (x : String) : String :=
  match t with
  | .seq a isList =>
    let xs := if isList then x ++ ".toArray" else x
    s!"({xs}.map (fun v => {numericArray a "v"}))"
  | _ => (value x t).number

private def leaf : Ty → Ty
  | .seq t _ => leaf t
  | t => t

/-- Keep native equality for homogeneous arrays. A mixed numeric comparison
promotes each leaf to its exact CEL number, including nested arrays. -/
private def arrayEq (a b : Ty) (x y : String) : Option String := do
  if (leaf a).numeric && (leaf b).numeric && (leaf a).wide != (leaf b).wide then
    return s!"{compareArrays a "Cel.Numeric.equal"} {numericArray a x} {numericArray b y}"
  let t ← (a.promoted.unify b.promoted).toOption
  if leaf t matches .map .. then return ← none
  let u := convert a t x
  let v := convert b t y
  if leaf t == .f64 then return s!"{compareArrays t "Cel.floatEq"} {u} {v}"
  return s!"({u} == {v})"

-- A null and a concrete non-null carrier compare unequal regardless
-- of their values. Keep the traversal so length and errors still matter.
private def comparator (a b : Ty) (body : String) : String :=
  if (a == .null && b.nonNull) || (b == .null && a.nonNull) then
    "(fun _ _ => false)"
  else s!"(fun a b => {body})"

private def equalAt (a b : Ty) (x y : String) : String :=
  match a,b with
  | .seq l isList, .seq r isList' =>
    let xs := if isList then x else x ++ ".toList"
    let ys := if isList' then y else y ++ ".toList"
    let cmp := comparator l r (equalAt l r "a" "b")
    (arrayEq a b x y).getD s!"Cel.listEqBy {xs} {ys} {cmp}"
  | .map k u,.map l v =>
    let cmp := comparator u v (equalAt u v "a" "b")
    if k == l && u == v then s!"Cel.mapEqBy {cmp} {x} {y}"
    else s!"Cel.mapEqWith {x} {y} (fun a b => {equalAt k l "a" "b"}) {cmp}"
  | _,_ =>
    let left := value x a
    let right := value y b
    if a == b && (a matches .enum _) then s!"{x}.toInt32 == {y}.toInt32"
    else if a.numeric && b.numeric && a.wide != b.wide then
      s!"Cel.Numeric.equal {left.number} {right.number}"
    else if a == b && !(a matches .enum _ | .f32) then s!"{x} == {y}"
    else s!"{left.atWidth} == {right.atWidth}"
termination_by structural a

-- Normalize enum leaves before dispatch. In particular, the structural
-- BEq for an optional enum distinguishes two encodings of the same number.
public def hintedEq (a b : Ty) (x y : String) : String :=
  s!"Cel.CelEq.equal? {(value x a).projectEnums false} {(value y b).projectEnums false}"

/-- Literal elements use CEL widths. Apply the same promotion on both
sides when the other collection uses a narrower protobuf carrier. -/
public def equal (a b : Ty) (x y : String) : String :=
  let t := a.promoted
  if a != b && t == b.promoted && (t matches .map .. | .seq ..) then
    equalAt t t (convert a t x) (convert b t y)
  else equalAt a b x y

-- Only static equality is total. Checked searches and uniqueness must
-- validate their inputs even when no pair of elements will be compared.
public def equalFn (a b : Ty) : String :=
  comparator a b (equal a b "a" "b")

end Term

end Protovalidate.Codegen.CEL
