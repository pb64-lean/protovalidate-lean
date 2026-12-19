module

public import Protovalidate.Codegen.Rules

/-! A slot in a validated structure is either an ordinary field or a real
oneof. Use the same construction and erasure for public refinements, CEL
views, and the certificate of the observations seen after construction. -/

public section
namespace Protovalidate.Codegen.Emit
open CEL

structure Arm where
  field : FieldPlan
  name : String
  accessor : String
  nested : Option String
  pred : Predicate

def Arm.base (a : Arm) := fieldIdent a.field.source.name
def Arm.ty (a : Arm) := (projection a.field.source).ty

def refined (t : String) (p : Predicate) :=
  if p.rules.isEmpty then t else "{ x : " ++ t ++ " // " ++ p.prop ++ " }"

def Arm.type (a : Arm) := refined (a.nested.getD (leanType a.ty)) a.pred

def Arm.erase (a : Arm) (x : String) :=
  if a.nested.isSome then x ++ ".toBase" else if !a.pred.rules.isEmpty then x ++ ".val" else x

structure Slot where
  key : String
  name : String
  fields : List FieldPlan
  arms : List Arm := []
  base : String
  optional : Bool
  required : Bool
  repeated : Bool := false
  nested : Option String := none
  pred : Predicate := ⟨[],none⟩
  present : String := ""
  elements : String := ""
  getter : String := ""

namespace Slot
def constrained (s : Slot) := !s.pred.rules.isEmpty
def checked (s : Slot) := s.constrained || s.nested.isSome
def group (s : Slot) := !s.arms.isEmpty
def unwrapped (s : Slot) := s.optional && s.required
def listChild (s : Slot) := s.repeated && s.nested.isSome
def baseName (s : Slot) := if s.group then ident s.key else fieldIdent s.key
def input (s : Slot) (b : String) := b ++ "." ++ s.baseName
def sumName (s : Slot) := ident (s.key ++ "_Type")
def sum (s : Slot) := s.nested.getD s.base

def type (s : Slot) :=
  let payload := match s.nested with
    | none => s.base
    | some n => if s.repeated then "Array " ++ n else n
  let t := refined payload s.pred
  if s.optional && !s.required then "Option " ++ protect t else t

def props (s : Slot) :=
  (if s.unwrapped then [s.present] else []) ++
  (if s.listChild && s.constrained then [s.elements] else []) ++
  (if s.checked then [s.name] else [])

def arrayValue (s : Slot) (b h : String) :=
  s!"(Protovalidate.mapArray {s.input b} {s.sum}.ofPred {h}{s.elements})"

def assemble (s : Slot) (b h : String) : String := Id.run do
  let x := s.input b
  let proof := h ++ s.name
  let extra := if s.required then " " ++ h ++ s.present else ""
  if s.optional then
    let mode := if s.required then "Required" else "Option"
    if s.constrained then return s!"(Protovalidate.subtype{mode} {x}{extra} {proof})"
    if let some n := s.nested then return s!"(Protovalidate.map{mode} {x} {n}.ofPred{extra} {proof})"
    if s.required then return s!"(Protovalidate.getSome {x}{extra})"
    return x
  let value := if s.listChild then s.arrayValue b h else x
  return if s.constrained then tuple [value,proof] else value

/-- Restore the protobuf layout at every nested validation boundary. -/
def erase (s : Slot) (x : String) : String := Id.run do
  if s.optional && !s.required then
    if s.constrained then return s!"({x}.map Subtype.val)"
    if let some n := s.nested then return s!"({x}.map {n}.toBase)"
    return x
  let raw := if s.constrained then x ++ ".val" else x
  let value := match s.nested with
    | none => raw
    | some n => if s.repeated then s!"({raw}.map {n}.toBase)" else raw ++ ".toBase"
  return if s.unwrapped then "(some " ++ value ++ ")" else value

/-- Erasure after construction. A plain subtype cancels definitionally. -/
def rebuilt (s : Slot) (b h : String) : String :=
  if s.optional then s.erase (s.assemble b h)
  else if s.listChild then s!"({s.arrayValue b h}.map {s.sum}.toBase)"
  else s.input b
end Slot

structure Fact where
  name : String
  prop : String
  check : String

structure Layout where
  plan : MessagePlan
  name : String
  schema : String
  base : String
  binder : String
  slots : List Slot
  rules : List String

def Layout.owners (l : Layout) :=
  if l.schema == l.name then l.name else l.name ++ " " ++ l.schema

def Layout.members (l : Layout) := l.plan.selections.toList.flatMap (·.fields)
def Layout.fields (l : Layout) := l.slots.flatMap Slot.props
def Layout.names (l : Layout) := l.slots.map (·.name)
def Layout.slot? (l : Layout) (f : FieldPlan) :=
  l.slots.find? (·.key == (f.source.oneof.getD f.source.name))

def plainSlot (g : File) (f : FieldPlan) (used : List String) : Except String Slot := do
  let d := f.source
  let t := (projection d).ty
  let child := g.child f
  let x := if t matches .seq .. then
    (child.map fun n => s!"(x.map {n}.toBase)").getD "x" else "x"
  let pred ← fieldRules g f x
  let nested := if (t matches .map ..) || (d.hasPresence && !pred.rules.isEmpty) then none else child
  return {
    key := d.name, name := memberName used d.name, fields := [f], base := leanType t
    optional := d.hasPresence, required := d.required && d.ignore != .always
    repeated := d.cardinality == .repeated, pred, nested }

def groupSlot (g : File) (p : MessagePlan) (used : List String) (key : String)
    (fields : List FieldPlan) : Except String Slot := do
  let plans ← fields.mapM fun f => do
    let pred ← fieldRules g f "x"
    let nested := if pred.rules.isEmpty then g.child f else none
    return (f,nested,pred)
  let validated := plans.any (fun (_,n,p) => n.isSome || !p.rules.isEmpty)
  -- Accessors live in the sum's namespace. Reserve all final constructor
  -- spellings first, including those renamed to avoid schema declarations.
  let mut names := fields.map (·.source.name)
  let mut ctors := #[]
  for f in fields do
    let n := f.source.name
    let name := if validated then memberName names n else fieldIdent n
    names := name :: names
    ctors := ctors.push name
  let mut arms := #[]
  for (field,nested,pred) in plans, name in ctors do
    let accessor := fresh names (field.source.name ++ "_or_default")
    names := accessor :: names
    arms := arms.push ({field, name, nested, pred, accessor := ident accessor} : Arm)
  let suffix := "." ++ ident (key ++ "_Type")
  return {
    key, name := memberName used key, fields, arms := arms.toList, optional := true
    base := root p.info.name ++ suffix, required := p.requiredOneofs.contains key
    nested := if validated then some (g.valid p.info.name ++ suffix) else none }

def ruleField (used : List String) (id : String) (i : Nat) :=
  let n := ruleName id i
  fresh (reserved ++ used) (if n.startsWith "schema" then "rule_" ++ n else n)

def layout (g : File) (p : MessagePlan) : Except String Layout := do
  let desc := p.info.desc
  let names := desc.oneof_decl.toList.filterMap (·.name)
  -- Getters and structure projections share the message namespace with
  -- its nested declarations, including the sums generated for real oneofs.
  let groups := names.filterMap fun key =>
    let fields := p.fields.toList.filter (·.source.oneof == some key)
    if fields.isEmpty then none else some (key,fields)
  let mut used := declarations p.info
  let members := p.selections.toList.flatMap (·.fields)
  let mut slots := #[]
  for f in p.fields do
    if f.source.oneof.isSome then continue
    let d := f.source.inMessageOneof members
    let f := {f with checks := {f.checks with ignore := d.ignore}}
    let s ← plainSlot g f used
    slots := slots.push s
    used := s.name :: used
  for (key,fs) in groups do
    let s ← groupSlot g p used key fs
    slots := slots.push s
    used := s.name :: used
  let mut result := #[]
  for s in slots do
    let getter := if !s.group && s.optional && !s.required && s.checked then
        fresh (reserved ++ used) (s.key ++ "D") else ""
    used := getter :: used
    result := result.push {s with getter}
  let mut rules := #[]
  for id in p.custom.toList.map (·.id) ++ List.replicate p.selections.size "message.oneof" do
    let key := ruleField used id rules.size
    used := key :: used
    rules := rules.push ("«" ++ key ++ "»")
  let mut finalSlots := #[]
  for s in result do
    let present := if s.unwrapped then fresh used (s.key ++ "_present") else ""
    used := present :: used
    let elements := if s.listChild && s.constrained then fresh used (s.key ++ "_elems") else s.name
    used := elements :: used
    finalSlots := finalSlots.push {s with present, elements}
  let name := g.localName p.info.name
  return {plan := p, name, schema := name ++ schemaSuffix p.info, base := root p.info.name,
          binder := fresh used "b", slots := finalSlots.toList, rules := rules.toList}

end Protovalidate.Codegen.Emit
