module

public import Protovalidate.Codegen.Annotation

/-! Typed rule programs in descriptor order. The elaborator requires a
certificate for each leaf and for every edge into an embedded message. -/

namespace Protovalidate.Codegen.Emit
open CEL

public def tree (children : List String) : String :=
  children.foldr (fun c r => s!"(.and {c} {r})") ".pass"

private def contents (n suffix : String) (c : Checks) (children : List String) (passive : Bool) : String :=
  if c.ignore == .always then ".pass" else
  let atom := s!"{n}.schemaStandard{suffix}Check"
  let std := if c.standard.isSome then [if passive then atom ++ ".source" else atom] else []
  let cel := (List.range c.custom.size).map fun i => s!"{n}.schemaCel{suffix}_{i}Check"
  tree (std ++ cel ++ children)

private def body (g : File) (n : String) (f : FieldPlan) (passive := false) : String :=
  let num := toString f.source.number
  let nested := (g.childSchema f).toList.map (· ++ ".schemaCheck")
  let item (k : String) (child : List String) :=
    let c := ((f.items.find? (·.1 == k)).map Prod.snd).getD {}
    let inner := contents n (num ++ "_" ++ itemKey k) c child passive
    s!"(.item {ignoreLit c.ignore} {c.required} {inner})"
  contents n num f.checks (match f.source.cardinality with
    | .singular => nested
    | .repeated => [s!"(.each {item "items" nested})"]
    | .map .. => [s!"(.keys {item "keys" []})", s!"(.values {item "values" nested})"]) passive

public def Contract.syntax (c : Contract) :=
  (if c.recognizers then "formats" else "plain") ++ " " ++ array c.classes

private def raw (g : File) (f : FieldPlan) (opt : Bool) : Except String String := do
  let x := if opt then "item" else "value"
  let p ← fieldRules g f x
  let child := g.child f
  let mut facts := []
  if opt && f.source.required && f.source.ignore != .always then facts := ["value.isSome"]
  if let some n := child then
    if f.source.cardinality == .repeated then facts := [s!"∀ item ∈ value, {n}.ValidPred item"]
  let mut pred := if p.rules.isEmpty then "" else p.prop
  if pred.isEmpty && f.source.cardinality == .singular then
    if let some n := child then pred := s!"{n}.ValidPred {x}"
  if !pred.isEmpty then
    facts := facts ++ [if opt then s!"∀ item, value = some item → ({pred})" else pred]
  return conj facts

public def fields (g : File) (contracts : Table Contract) (l : Layout) : Gen Unit := do
  for s in l.slots do
    for f in s.fields do
      let t := (projection f.source).ty
      let optional := s.optional && !s.group
      let mode := if optional then "optional" else if s.group then "arm"
        else if t.wide == .f64 then "floating" else "plain"
      let present := if optional then "value.isSome" else if s.group then "true"
        else if mode == "floating" then "Protovalidate.Schema.nonzero (Cel.Source.reflect value)"
        else implicitHas t "value"
      let contents := if optional then observed g l.plan.info f "value" else "Cel.Source.reflect value"
      let c := fieldContract g contracts f
      line s!"pv_field {l.schema} {f.source.number} {mode} {c.syntax} (value : {leanType t})"
      let value := s.input l.binder
      line s!"  ({l.binder} : {l.base}) ({value}) ({payload f value})"
      line s!"  {array (l.members.map quote)} ({body g l.schema f})"
      line s!"  ({present}) ({contents}) ({← raw g f optional})"


private def groups (l : Layout) := l.slots.filter Slot.group

private def groupNames (s : Slot) := s.fields.map (·.source.name)

public def passive (g : File) (l : Layout) : Gen Unit := do
  let n := l.schema
  let choices := (groups l).map fun s => s!"(.oneof {array ((groupNames s).map quote)} false)"
  let fs := l.plan.fields.toList.map fun f =>
    let ty := (projection f.source).ty
    let ctor := if !f.source.hasPresence && ty.wide == .f64 then ".implicitField" else ".field"
    s!"({ctor} ({n}.schemaField{f.source.number}.inMessageOneof []) {body g n f true})"
  line s!"@[expose] meta def {n}.schemaRules : Protovalidate.Schema.MessageRules :="
  line s!"  .message {quote l.plan.info.name} {tree (choices ++ fs)}\n"

public def rawFacts (g : File) (l : Layout) : Except String (List Fact) := do
  let mut facts := []
  for s in l.slots do
    let mut fs ← fieldFacts g l s
    if s.listChild && s.constrained then
      let some f := s.fields.head? | throw s!"missing field {s.key}"
      let pred ← fieldRules g f (s.input l.binder)
      fs := fs.map fun q => if q.name == s.name then {q with prop := pred.prop} else q
    facts := facts ++ fs
  return facts ++ (← messageFacts l (·.input l.binder))

public def inputs (l : Layout) := l.slots.flatMap fun s =>
  if s.optional then s.props else if s.listChild then [s.elements] else []

public def rebuild (g : File) (l : Layout) : Gen Unit := do
  let b := l.binder
  let facts ← rawFacts g l
  let params := inputs l
  let types ← params.mapM fun key => do
    let some f := facts.find? (·.name == key) | throw s!"missing input {key}"
    pure f.prop
  let data := record (l.slots.map fun s => s.baseName ++ " := " ++ s.rebuilt b "")
  let required := (l.slots.filter Slot.unwrapped).map Slot.present
  -- schemaValue lists fields in descriptor order. Each real oneof occupies
  -- a contiguous run, even when oneof_decl is ordered differently.
  let sums := l.plan.fields.toList.filterMap fun f => do
    let key ← f.source.oneof
    let s ← l.slots.find? (·.key == key)
    guard (s.checked && (← s.fields.head?).source.number == f.source.number)
    return s
  let parts := sums.map fun s => s!"({s.input b}, {s.fields.length}, {array s.props}, {s.sum})"
  let laws := (sums.flatMap Slot.arms).filterMap fun a => do
    guard a.nested.isSome
    return (← g.childSchema a.field) ++ ".schema_observe_ofPred"
  line s!"pv_rebuild {l.owners} ({b} : {l.base}) {array params} {array types}"
  line s!"  ({data})"
  line s!"  {array required} {array parts} {array laws.eraseDups}"

public def plan (g : File) (c : Contract) (l : Layout) : Gen Unit := do
  let n := l.schema
  let b := l.binder
  let input := s!"({b} : {l.base})"
  let fs ← rawFacts g l
  let ms := (← messageFacts l (·.input b)).drop l.plan.custom.size
  let mut steps := []
  let mut arms := []
  for sel in l.plan.selections, fact in ms, i in [:ms.length] do
    let name := s!"{n}.schemaSelection{i}"
    let ids ← sel.fields.mapM fun key => do
      let some f := l.plan.fields.find? (·.source.name == key) | throw s!"unknown field {key}"
      pure s!"{n}.schemaFound{f.source.number}"
    line s!"pv_selection {name} {input} {array (sel.fields.map quote)} {sel.required} {array ids}"
    line s!"  ({fact.prop}) (()) selection"
    steps := steps ++ [name]
  let gs := groups l
  for s in gs, i in [:gs.length] do
    let name := s!"{n}.schemaGroup{i}"
    let x := s.input b
    let ids := fun stem => array (s.fields.map fun f => s!"{n}.schema{stem}{f.source.number}")
    let p := if s.required then x ++ ".isSome" else "True"
    line s!"pv_selection {name} {input} {array ((groupNames s).map quote)} {s.required} {ids "Found"}"
    line s!"  ({p}) ({x}) group"
    if s.checked then
      let law := s!"{n}.schemaArms{i}"
      line s!"pv_arms {law} {input} ({x}) (∀ x, {x} = some x → {s.sum}.ValidPred x)"
      line s!"  {ids "Part"} [{s.sum}.ValidPred]"
      arms := arms ++ [law]
    steps := steps ++ [name]
  steps := steps ++ l.plan.fields.toList.map (fun f => s!"{n}.schemaPart{f.source.number}")
  steps := steps ++ (List.range l.plan.custom.size).map (fun i => s!"{n}.schemaCelMessage_{i}Check")
  line s!"@[expose] meta def {n}.schemaPred {input} : Prop :="
  line ("  " ++ " ∧\n  ".intercalate (fs.map (protect ·.prop) ++ ["True"]))
  line s!"pv_plan {n} {input} {c.syntax}"
  line s!"  {array steps} {array arms}"

private def listLift (g : File) (n : String) (s : Slot) (b : String) : Except String String := do
  let some f := s.fields.head? | throw s!"missing field {s.key}"
  let num := toString f.source.number
  let c := f.checks
  let std := if c.standard.any (fun st => !st.ids.isEmpty) then [s!"{n}.schemaStandard{num}Check"] else []
  let custom := (List.range c.custom.size).map fun i => s!"{n}.schemaCel{num}_{i}Check"
  let check := (std ++ custom).foldr (fun x r => if r.isEmpty then x else s!"(.and {x} {r})") ""
  let mode := if check.isEmpty then "requiredOnly" else if c.required then "required"
    else if c.ignore == .ifZeroValue then "ignoreZero" else "plain"
  let schema := (g.childSchema f).getD s.sum
  let owner := if schema == s.sum then s.sum else protect (comma [s.sum,schema])
  return protect (comma [s.name,s.input b,owner,s.elements,mode,if check.isEmpty then ".pass" else check])

public def bridge (g : File) (c : Contract) (l : Layout) : Gen Unit := do
  let n := l.schema
  let msg := (List.range l.plan.custom.size).map fun i => s!"{n}.schemaCelMessage_{i}Check"
  let selections := (List.range l.plan.selections.size).map fun i => s!"{n}.schemaSelection{i}"
  let lifts ← (l.slots.filter (fun s => s.listChild && s.constrained)).mapM (listLift g n · l.binder)
  let views ← Access.lemmas l
  line s!"pv_bridge {l.owners} ({l.binder} : {l.base}) {c.syntax}"
  line s!"  {array (l.fields ++ l.rules)} {array (inputs l)}"
  line s!"  {array (msg ++ selections)} {array lifts} {array views}\n"

end Protovalidate.Codegen.Emit
