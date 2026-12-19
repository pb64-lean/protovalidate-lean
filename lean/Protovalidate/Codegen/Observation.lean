module

public import Protovalidate.Codegen.Refine

/-! Emit the observation boundary before compiling any constraints.
Observe ignored fields too. Their protobuf values remain visible to CEL. -/

namespace Protovalidate.Codegen.Emit
open CEL

private def absent : Ty → String
  | .string => ".string \"\"" | .bytes => ".bytes []" | .bool => ".boolean false"
  | .timestamp => ".timestamp 0" | .duration => ".duration 0"
  | .seq .. => ".list []" | .map .. => ".map []"
  | .msg n _ => ".defaultObject " ++ quote n
  | .f32 | .f64 => ".double 0"
  | .u32 | .u64 => ".unsigned 0"
  | _ => ".signed 0"

public def input (f : FieldPlan) (x : String) :=
  x ++ "." ++ f.source.oneof.elim (fieldIdent f.source.name) ident

public def payload (f : FieldPlan) (x : String) :=
  if f.source.oneof.isSome then
    s!"(match {x} with | some (.{fieldIdent f.source.name} v) => some v | _ => none)"
  else x

public def observed (g : File) (owner : MessageInfo) (f : FieldPlan) (x : String)
    (recursive := false) : String :=
  let t := (projection f.source).ty
  let schema := fun n => ((g.observation n).dropPrefix "_root_.").toString ++ ".schemaValue"
  match t with
  | .msg n _ =>
    let opt := payload f x
    if recursive then
      s!"(match h : {opt} with | some child => {schema n} child | none => {absent t})"
    else s!"(({opt}.map {schema n}).getD ({absent t}))"
  | .seq (.msg n _) _ =>
    let xs := if recursive then x ++ ".toList.attach" else x ++ ".toList"
    let fn := if recursive then s!"fun item => {schema n} item.val" else schema n
    s!"(.list ({xs}.map {fn}))"
  | .map _ (.msg n _) =>
    let xs := if recursive then x ++ ".entries.toList.attach" else x ++ ".toList"
    let pair := if recursive then "entry.val" else "entry"
    s!"(.map ({xs}.map fun entry => (Cel.Source.reflect {pair}.1, {schema n} {pair}.2)))"
  | _ => s!"(Cel.Source.reflect {(view f x owner).value})"

private def recursiveFields (g : File) (p : MessagePlan) : List String :=
  p.fields.toList.filterMap fun f => do
    let t := (projection f.source).ty
    let .msg n _ := (if t matches .seq .. | .map .. then t.element else t) | none
    guard ((g.reachable #[n]).contains p.info.name)
    return f.source.name

private def defaults (g : File) (p : MessagePlan) : Gen Unit := do
  let n := g.observation p.info.name
  line s!"@[expose, instance_reducible] meta def {n}.schemaDefaultField : String → Option (Bool × Cel.Source.Value)"
  for f in p.fields do
    line s!"  | {quote f.source.name} => some (false, {absent (projection f.source).ty})"
  line "  | _ => none\n"

private def object (g : File) (p : MessagePlan) : Gen Unit := do
  let n := g.observation p.info.name
  let b := root p.info.name
  let recs := recursiveFields g p
  line s!"@[expose, instance_reducible] meta def {n}.schemaValue (v : {b}) : Cel.Source.Value :="
  let entries := p.fields.map fun f =>
    let x := input f "v"
    let obs := observed g p.info f x (recs.contains f.source.name)
    let present := if recs.contains f.source.name && (f.source.cardinality matches .map ..) then
      s!"(!{x}.entries.isEmpty)" else (view f x p.info).present
    s!"({quote f.source.name}, {present}, {obs})"
  line ("  .object " ++ quote p.info.name ++ " [" ++ ",\n    ".intercalate entries.toList ++ "]")
  if recs.isEmpty then return
  line "termination_by sizeOf v"
  line "decreasing_by\n  all_goals"
  for f in p.fields do
    if !recs.contains f.source.name then continue
    match f.source.cardinality with
    | .map .. =>
      let x := input f "v"
      line "    try have member := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp entry.property)"
      line "    try have pairBound : sizeOf entry.val.2 < sizeOf entry.val := by cases entry.val; simp; omega"
      line s!"    have mapSize{f.source.number} : sizeOf {x} = 1 + sizeOf {x}.entries := by cases {x}; simp"
    | .repeated => line "    try have member := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp item.property)"
    | _ => pure ()
  line s!"    cases v\n    simp_all [{b}.mk.sizeOf_spec]\n    omega"

private def locality (g : File) (n : String) :=
  if g.pathOf n == g.path then "" else " imported"

private def slots (g : File) (p : MessagePlan) : Gen Unit := do
  let n := g.observation p.info.name
  let b := root p.info.name
  let recs := recursiveFields g p
  for f in p.fields do
    let t := (projection f.source).ty
    let x := input f "v"
    let v := view f x p.info
    let value := v.value
    let entries := recs.contains f.source.name && (t matches .map ..)
    let kind := if entries then "entries" else if t matches .msg .. then "branch" else
      if t == .f32 then "single" else "leaf"
    let output := if t == .f32 then "Float" else leanType t
    let present := if entries then s!"(!{x}.entries.isEmpty)" else v.present
    let getter := if kind == "branch" then payload f x else value
    let obs := if entries then observed g p.info f x true else
      if t matches .msg .. then observed g p.info f x else s!"(Cel.Source.reflect {value})"
    line s!"pv_slot {n} {f.source.number} {quote f.source.name} (v : {b})"
    line s!"  {present}, {obs}, {kind} ({output}) {getter}{locality g p.info.name}"
  line

public def observations (g : File) : Gen Unit := do
  let names := g.reachable g.locals
  let mut plans := #[]
  let mut enums := (g.cat.enumFiles.toList.filterMap fun (k,path) =>
    if path == g.path then some k else none).mergeSort
  for n in names do
    if g.pathOf n != g.path && g.sees (g.pathOf n) then continue
    let some p := g.plans.messages[n]? | throw s!"missing observation {n}"
    plans := plans.push p
    for f in p.fields do
      let t := (projection f.source).ty
      for ty in [t,t.element] do
        if let .enum e := ty then
          if !g.sees (g.pathOf e) && !enums.contains e then enums := e :: enums
  for e in enums do line s!"pv_enum {g.observation e} : {root e}{locality g e}"
  if plans.isEmpty then return
  for p in plans do defaults g p
  line "mutual"
  for p in plans do object g p
  line "end\n"
  for p in plans do
    let name := p.info.name
    line s!"pv_object {g.observation name} : {root name} {quote name}{locality g name}"
  line
  for p in plans do slots g p

end Protovalidate.Codegen.Emit
