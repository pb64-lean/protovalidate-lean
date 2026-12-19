module

public import Protovalidate.Codegen.Elaborate
public import Protovalidate.Cel.SourceWitness

/-! Representative protobuf projections for arbitrary-input compiler tests.
Each lookup is proved once on the carrier, independently of the CEL rule. -/

@[expose] public section
open Cel.Source Cel.Source.Compiler
structure Sample where
  text : String
  count : Int64
  optional : Option String

instance sampleReflect : Cel.Source.Reflect Sample where
  reflect x := .object "Sample" [
    ("text", true, Cel.Source.reflect x.text), ("count", true, Cel.Source.reflect x.count),
    ("optional", x.optional.isSome, Cel.Source.reflect (x.optional.getD ""))]

inductive Choice where
  | text (value : String)
  | count (value : Int64)
structure ChoiceSample where
  choice : Option Choice
def ChoiceSample.text (value : ChoiceSample) : String := match value.choice with
  | some (.text value) => value
  | _ => ""
instance choiceReflect : Cel.Source.Reflect ChoiceSample where
  reflect x := .object "ChoiceSample" [
    ("text", x.choice.any (· matches .text _), .string x.text)]

inductive SampleEnum where
  | first
  | alias
  | unknown (value : Int32)
def SampleEnum.toInt32 : SampleEnum → Int32
  | .first | .alias => 1
  | .unknown value => value
instance : Cel.Source.Reflect SampleEnum := ⟨fun value => .signed value.toInt32.toInt⟩

inductive EnumChoice where
  | tier (value : SampleEnum)
  | text (value : String)
structure EnumChoiceSample where
  choice : Option EnumChoice
instance enumChoiceReflect : Reflect EnumChoiceSample where
  reflect x := .object "EnumChoiceSample" [
    ("tier", x.choice.any (· matches .tier _),
      match x.choice with | some (.tier tier) => .signed tier.toInt32.toInt | _ => .signed 0)]

structure NestedInner where
  count : Int64
  deriving Inhabited
structure NestedMiddle where
  inner : Option NestedInner
  deriving Inhabited
structure NestedOuter where
  middle : Option NestedMiddle
  deriving Inhabited
instance nestedInnerReflect : Reflect NestedInner where
  reflect x := .object "NestedInner" [("count", x.count != 0, .signed x.count.toInt)]
instance nestedMiddleReflect : Reflect NestedMiddle where
  reflect x := .object "NestedMiddle" [("inner", x.inner.isSome,
    match x.inner with | some v => Cel.Source.reflect v | none => .defaultObject "NestedInner")]
instance nestedOuterReflect : Reflect NestedOuter where
  reflect x := .object "NestedOuter" [("middle", x.middle.isSome,
    match x.middle with | some v => Cel.Source.reflect v | none => .defaultObject "NestedMiddle")]
class NestedDefaults (native : Cel.Source.Primitives.Native) : Prop where
  inner : native.defaultField "NestedInner" "count" = some (false, .signed 0)
  middle : native.defaultField "NestedMiddle" "inner" = some (false, .defaultObject "NestedInner")

structure Inner (α : Type) where
  qty : α
  deriving Inhabited
structure Row (α : Type) where
  count : α
  inner : Option (Inner α)
def Row.innerD [Inhabited α] (row : Row α) : Inner α := row.inner.getD default
structure Table (α : Type) where
  tag : String
  rows : Array (Row α)
instance innerReflect [Inhabited α] [BEq α] [Cel.Source.Reflect α] : Cel.Source.Reflect (Inner α) :=
  ⟨fun inner => .object "Inner" [("qty", inner.qty != default, Cel.Source.reflect inner.qty)]⟩
instance rowReflect [Inhabited α] [BEq α] [Cel.Source.Reflect α] : Cel.Source.Reflect (Row α) :=
  ⟨fun row => .object "Row" [("count", true, Cel.Source.reflect row.count),
                            ("inner", row.inner.isSome, match row.inner with
                              | some value => Cel.Source.reflect value
                              | none => .defaultObject "Inner")]⟩
class InnerDefaults (native : Cel.Source.Primitives.Native) (α : Type) [Inhabited α] [Cel.Source.Reflect α] : Prop where
  qty : native.defaultField "Inner" "qty" = some (false, Cel.Source.reflect (default : α))
instance tableReflect [Inhabited α] [BEq α] [Cel.Source.Reflect α] : Cel.Source.Reflect (Table α) :=
  ⟨fun table => .object "Table" [("tag", true, Cel.Source.reflect table.tag),
                                ("rows", true, Cel.Source.reflect table.rows)]⟩

instance : Inhabited SampleEnum := ⟨.unknown 0⟩
instance : Projection SampleEnum Int64 where
  cast x := x.toInt32.toInt64
  same _ := by simp [reflect, Reflect.reflect]

instance : ReadPath n Sample ["text"] String := ⟨(·.text), fun _ => rfl⟩
instance : ReadPath n Sample ["count"] Int64 := ⟨(·.count), fun _ => rfl⟩
instance : ReadPath n Sample ["optional"] String := ⟨(·.optional.getD ""), fun _ => rfl⟩
instance : HasPath n Sample [] "optional" := ⟨(·.optional.isSome), fun _ => rfl⟩

instance : ReadPath n ChoiceSample ["text"] String where
  get x := match x.choice with | some (.text v) => v | _ => default
  correct x := by rcases x with ⟨_ | (_ | _)⟩ <;> rfl

instance : HasPath n ChoiceSample [] "text" where
  test x := x.choice.any (· matches .text _)
  correct x := by rcases x with ⟨_ | (_ | _)⟩ <;> rfl

instance : ReadPath n EnumChoiceSample ["tier"] SampleEnum where
  get x := match x.choice with | some (.tier v) => v | _ => default
  correct x := by rcases x with ⟨_ | (_ | _)⟩ <;> rfl

instance : HasPath n EnumChoiceSample [] "tier" :=
  ⟨fun x => x.choice.any (· matches .tier _), fun _ => rfl⟩

instance [NestedDefaults n] : ReadPath n NestedOuter ["middle","inner","count"] Int64 where
  get x := ((x.middle.getD default).inner.getD default).count
  correct x := by
    rcases x with ⟨_ | ⟨_ | _⟩⟩
    all_goals
      simp [selectFields, select, Value.field?, reflect, Reflect.reflect,
        NestedDefaults.inner, NestedDefaults.middle, bind, Except.bind] <;> rfl

instance [NestedDefaults n] : HasPath n NestedOuter ["middle","inner"] "count" where
  test x := ((x.middle.getD default).inner.getD default).count != 0
  correct x := by
    rcases x with ⟨_ | ⟨_ | _⟩⟩
    all_goals
      simp [selectFields, select, Value.field?, reflect, Reflect.reflect,
        NestedDefaults.inner, NestedDefaults.middle, bind, Except.bind] <;> rfl

section
variable [Inhabited α] [BEq α] [Reflect α]

instance : ReadPath n (Table α) ["tag"] String := ⟨(·.tag), fun _ => rfl⟩
instance : ReadPath n (Table α) ["rows"] (Array (Row α)) := ⟨(·.rows), fun _ => rfl⟩
instance : ReadPath n (Row α) ["count"] α := ⟨(·.count), fun _ => rfl⟩

instance [InnerDefaults n α] : ReadPath n (Row α) ["inner","qty"] α where
  get x := (x.inner.getD default).qty
  correct x := by
    rcases x with ⟨_, _ | _⟩
    all_goals
      simp [selectFields, select, Value.field?, reflect, Reflect.reflect,
        InnerDefaults.qty (α := α), bind, Except.bind] <;> rfl

def fixtureFields (α : Type) [Inhabited α] [Reflect α] : Defaults
  | "NestedInner", "count" => some (false, .signed 0)
  | "NestedMiddle", "inner" => some (false, .defaultObject "NestedInner")
  | "Inner", "qty" => some (false, reflect (default : α))
  | _,_ => none

theorem defaults_nonvacuous (α : Type) [Inhabited α] [Reflect α] (t : Cel.Timestamp) :
    ∃ n, NestedDefaults n ∧ InnerDefaults n α ∧ Floating n ∧ FloatingClassification ∧
      FloatingParsing n ∧ FloatingText n ∧ TimeParsing n ∧ Clock n t ∧ Recognizes n := by
  obtain ⟨fp, fc, parse, text, tp, clock, recs, _⟩ := contracts t (fixtureFields α) default
  exact ⟨backend t (fixtureFields α), ⟨rfl,rfl⟩, ⟨rfl⟩, fp, fc, parse, text, tp, clock, recs⟩

end

open Protovalidate.Codegen.CEL

private meta def fixtureContext (ty : String) (type : Proof.T) : Except String Context := do
  let elem := (Ty.fromKind? (ty.dropPrefix "Table ").toString).getD .unknown
  let enum := if ty.endsWith "SampleEnum" then some (Ty.enum "SampleEnum") else none
  let root ← Ty.ofLean type.raw enum
  let field (owner name : String) : Except String Field := do
    match owner,name with
    | "Sample","text" => return {name,ty := .string}
    | "Sample","count" => return {name,ty := .i64}
    | "Sample","optional" => return {name,ty := .string,optional := true}
    | "ChoiceSample","text" => return {name,ty := .string,oneof := some "choice"}
    | "EnumChoiceSample","tier" => return {name,ty := .enum "SampleEnum",oneof := some "choice"}
    | "NestedOuter","middle" => return {name,ty := .msg "NestedMiddle",optional := true}
    | "NestedMiddle","inner" => return {name,ty := .msg "NestedInner",optional := true}
    | "NestedInner","count" => return {name,ty := .i64, implicitPresence := true}
    | _,"tag" => return {name,ty := .string}
    | _,"rows" => return {name,ty := .seq (.msg s!"Row {elem}")}
    | _,"count" | _,"qty" => return {name,ty := elem}
    | _,"inner" => return {name,ty := .msg s!"Inner {elem}",optional := true}
    | _,_ => throw s!"unknown fixture field {owner}.{name}"
  return {root,field}

elab "derive_cel " name:ident ty:str src:str : command => do
  let type := ty.getString
  let .ok ast := parse src.getString | throwError "invalid CEL expression {src}"
  let input ← Proof.term type
  let .ok ctx := fixtureContext type input | throwError "unrecognized fixture type {type}"
  let native := Lean.mkIdent `native
  let mut extra : Array Proof.B := #[]
  if type.endsWith "NestedOuter" then
    extra := extra.push (← `(bracketedBinder| [NestedDefaults $native]))
  let needsDefault := fold (fun e nested => match e with
    | .select (.select _ "inner" _) "qty" _ => true
    | _ => nested.any id) ast
  if type.startsWith "Table " && needsDefault then
    let elem ← Proof.term (type.dropPrefix "Table ").toString
    extra := extra.push (← `(bracketedBinder| [InnerDefaults $native $elem]))
  Proof.declare name input ctx ast extra
