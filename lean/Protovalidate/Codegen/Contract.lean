module

public import Protovalidate.Codegen.Observation

/-! Derive theorem parameters from declarations reachable in the request.
A singular edge follows its defining module. A collection uses the element
instance of the module doing the lookup. Keep distinct owners of a shared
proto, even when their default dictionaries agree definitionally. -/

public section
namespace Protovalidate.Codegen.Emit
open CEL

structure Contract where
  classes : List String := []
  recognizers : Bool := false
  deriving Inhabited

def Contract.add (a b : Contract) : Contract :=
  ⟨(a.classes ++ b.classes).eraseDups, a.recognizers || b.recognizers⟩

def Contract.binders (c : Contract) :=
  let classes := c.classes.map fun s => " [" ++ s ++ "]"
  (if c.recognizers then " (recognized : Cel.Source.Primitives.Recognizers native)" else "") ++
    String.join classes

def Contract.args (c : Contract) := if c.recognizers then "native recognized" else "native"

def messageOf : Ty → Option String
  | .msg n _ | .seq (.msg n _) _ | .map _ (.msg n _) => some n
  | _ => none

def File.dictionaries (g : File) (t : Ty) : List (String × String) := Id.run do
  let some first := messageOf t | return []
  let mut todo := [(first,g)]
  let mut seen := #[]
  -- Each (owner, message) pair can push its outgoing edges only once.
  let edges := g.plans.messages.values.foldl (fun n m => n + m.fields.size) 0
  for _ in [:1 + edges * (g.cfg.imports.size + g.cat.targets.size + 1)] do
    let (name,parent) :: rest := todo | break
    todo := rest
    let some p := g.plans.messages[name]? | continue
    let owner := if parent.sees p.info.file then g.atFile p.info.file else parent
    let decl := owner.observation name
    if seen.contains (name,decl) then continue
    seen := seen.push (name,decl)
    for f in p.fields.reverse do
      let ty := (projection f.source).ty
      if let some child := messageOf ty then
        todo := (child, if ty matches .msg .. then owner else g) :: todo
  return seen.toList

def File.defaults (g : File) (t : Ty) :=
  (g.dictionaries t).map (·.2 ++ ".SchemaDefaults")

def compilerClass (name : String) :=
  "Cel.Source.Compiler." ++ name ++ if name == "FloatingClassification" then "" else " native"

def celContract (g : File) (t : Ty) (cs : Array Custom) : Contract :=
  if cs.isEmpty then {} else
  let ds := (g.defaults t).map (· ++ " native")
  let classes := cs.toList.flatMap fun c =>
    ((requirements c.checked).eraseDups.mergeSort.map compilerClass) ++ ds
  {classes := classes.eraseDups}

def standardContract (t : Ty) (std : Option StandardPlan) : Contract :=
  match std.map StandardPlan.source with
  | some (.string r) => {recognizers := r.pattern.isSome || r.format.isSome}
  | some (.double ..) => floating
  | some (.repeated _ true) => if t.element.wide == .f64 then floating else {}
  | _ => {}
where
  floating := {classes := ["Floating","FloatingClassification"].map compilerClass : Contract}

def itemTy (t : Ty) (key : String) := if key == "keys" then t.iterator else t.element
def itemKey (k : String) := if k == "items" then "item" else k

def fieldContract (g : File) (deps : Table Contract) (f : FieldPlan) : Contract := Id.run do
  let t := (projection f.source).ty
  let mut c := standardContract t f.checks.standard
  for (k,item) in f.items do c := c.add (standardContract (itemTy t k) item.standard)
  c := c.add (celContract g t f.checks.custom)
  for (k,item) in f.items do c := c.add (celContract g (itemTy t k) item.custom)
  return c.add ((f.child.bind (deps[·]?)).getD {})

def File.contracts (g : File) : Table Contract := Id.run do
  let mut deps := {}
  for name in g.plans.validated do
    let some p := g.plans.messages[name]? | continue
    let owner := g.atFile p.info.file
    let mut c := celContract owner (.msg name) p.custom
    for f in p.fields do c := c.add (fieldContract owner deps f)
    deps := deps.insert name c
  return deps

private def rules (g : File) (name : String) (ty : Ty) (custom : Array Custom) : Gen Unit := do
  if custom.isEmpty then return
  let ds := array (g.defaults ty)
  for c in custom, i in [:custom.size] do
    line s!"pv_cel {name}_{i} ({leanType ty}) {quote c.source.original} {ds}"

def certificates (g : File) (l : Layout) : Gen Unit := do
  let stem := l.schema ++ ".schemaCel"
  for f in l.plan.fields do
    let name := stem ++ toString f.source.number
    let t := (projection f.source).ty
    rules g name t f.checks.custom
    for (k,c) in f.items do rules g (name ++ "_" ++ itemKey k) (itemTy t k) c.custom
  rules g (stem ++ "Message") (.msg l.plan.info.name) l.plan.custom

end Protovalidate.Codegen.Emit
