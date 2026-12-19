module

public import Protovalidate.Codegen.Schema
public import Protovalidate.Codegen.Lower

/-! File ownership is determined by the proto import graph. A consumer
can see a validator that its dependency could only observe as a base type. -/

public section
namespace Protovalidate.Codegen.Emit
open google.protobuf CEL

abbrev Gen := StateT (Array String) (Except String)

def line (s : String := "") : Gen Unit := modify (·.push s)

def render (emit : Gen Unit) : Except String String := do
  let (_,ls) ← emit.run #[]
  return String.intercalate "\n" ls.toList ++ "\n"

def root (name : String) := "_root_." ++ qualified (name.splitOn ".")
def ns (pkg : String) := qualified ((if pkg.isEmpty then [] else pkg.splitOn ".") ++ ["Valid"])

def leanType : Ty → String
  | .enum n | .msg n _ => root n
  | .seq t _ => "Array " ++ protect (leanType t)
  | .map k v => "Std.HashMap " ++ protect (leanType k) ++ " " ++ protect (leanType v)
  | t => t.label

def fieldIdent (name : String) := ident (Protobuf.Codegen.sanitizeFieldName name)

private def constructors := ["mk","rec","recOn","casesOn","noConfusion","noConfusionType","below","brecOn",
    "ctorIdx","ctorElim","ctorElimType","_sizeOf_1","_sizeOf_inst"]

private def intrinsic := ["ValidPred","ofPred","checkPred","instDecidableValidPred","toBase","validate","validate_sound",
    "validate_complete","validate_source_sound","validate_source_complete","decodeValid",
    "decodeValid_sound"] ++ constructors

def structureNames := constructors ++ predicateNames
def reserved := "SchemaDefaults" :: intrinsic ++ predicateNames

private def nestedTypes (m : MessageInfo) :=
  m.desc.nested_type.toList.filterMap (·.name) ++ m.desc.enum_type.toList.filterMap (·.name)

private def siblings (m : MessageInfo) :=
  let groups := m.desc.oneof_decl.toList.filterMap (·.name)
  let sums := m.desc.field.toList.filterMap fun f => do
    return (← (m.oneof? f).bind (·.name)) ++ "_Type"
  groups ++ sums.eraseDups ++ nestedTypes m ++ m.desc.field.toList.filterMap (·.name)

-- Structural operations such as validate and toBase are part of the
-- validator API. Only a nested type occupying one of them needs an alias.
private def nestedName (m : MessageInfo) (key : String) :=
  if intrinsic.contains key then fresh (siblings m) key else key

def declarations (m : MessageInfo) :=
  siblings m ++ ((nestedTypes m).filter intrinsic.contains).map (nestedName m)

/-- All schema declarations (including numbered helpers and instances)
share a namespace. Move it as a unit if a nested type occupies a reserved
schema name. This choice depends only on the defining descriptor. -/
def schemaSuffix (m : MessageInfo) :=
  if (nestedTypes m).any (fun n => n.startsWith "schema" || n == "SchemaDefaults") then
    "." ++ fresh (declarations m) "schema"
  else ""

def memberName (used : List String) (name : String) : String :=
  ident (if reserved.contains name || name.startsWith "schema" then fresh used ("field_" ++ name) else name)

def violation (path id msg : String) : String :=
  "⟨" ++ path ++ ", " ++ id ++ ", " ++ msg ++ "⟩"

def customError (path : String) (c : Custom) :=
  violation (quote path) (quote c.id) (quote (if c.message.isEmpty then c.source.original else c.message))

def lines (ss : List String) := String.intercalate "\n" ss
def comma (ss : List String) := String.intercalate ", " ss
def record (ss : List String) := "{ " ++ comma ss ++ " }"
def array (ss : List String) := "[" ++ comma ss ++ "]"
def tuple (ss : List String) := "⟨" ++ comma ss ++ "⟩"
def conj (ps : List String) := if ps.isEmpty then "True" else String.intercalate " ∧ " (ps.map protect)
def indented (n : Nat) (s : String) :=
  let pad := String.ofList (List.replicate n ' ')
  pad ++ s.replace "\n" ("\n" ++ pad)

structure File where
  cfg : Config
  cat : Catalog
  plans : Analysis
  path : String
  desc : FileDescriptorProto

namespace File

def packageName (g : File) (path : String) := (g.cat.files[path]?.bind (·.package)).getD ""
def pkg (g : File) := g.desc.package.getD ""
private def typeName (g : File) (pkg name : String) : String := Id.run do
  let mut scope := pkg
  let mut parts := #[]
  for key in (name.dropPrefix (pkg ++ ".")).toString.splitOn "." do
    let part := (g.cat.messages[scope]?.map (nestedName · key)).getD key
    parts := parts.push part
    scope := qualify scope key
  return qualified parts.toList

def localName (g : File) (name : String) := g.typeName g.pkg name
def pathOf (g : File) (name : String) := (g.cat.messages[name]?.map (·.file)).getD (g.cat.enumFiles.getD name "")
def valid (g : File) (name : String) :=
  let pkg := g.packageName (g.pathOf name)
  "_root_." ++ ns pkg ++ "." ++ g.typeName pkg name
def modules (g : File) (path : String) : Option Modules :=
  if g.cat.targets.contains path then some g.cfg.modules else g.cfg.imports[path]?

def sees (g : File) (path : String) : Bool :=
  path == g.path || ((g.modules path).isSome && (g.cfg.visible[g.path]?.all (·.contains path)))

def atFile (g : File) (path : String) : File :=
  {g with path, desc := g.cat.files.getD path default}

def observation (g : File) (name : String) : String :=
  let suffix := (g.cat.messages[name]?.map schemaSuffix).getD ""
  if g.sees (g.pathOf name) then g.valid name ++ suffix
  else
    let owner := (g.modules g.path).getD g.cfg.modules
    "_root_." ++ protoModule owner.valid g.path ++ ".Imported." ++ qualified (name.splitOn ".") ++ suffix

def locals (g : File) := g.cat.order.filter fun n =>
  g.pathOf n == g.path && g.plans.messages.contains n

def validators (g : File) := g.plans.validated.filter fun n => g.pathOf n == g.path

private def validatedChild (g : File) (f : FieldPlan) :=
  f.child.filter g.plans.validated.contains

def child (g : File) (f : FieldPlan) := (g.validatedChild f).map g.valid
def childSchema (g : File) (f : FieldPlan) := (g.validatedChild f).map g.observation

/-- One vertex per observable type in this file. A collection's elements
use the Reflect instances of the module evaluating the expression. -/
def reachable (g : File) (seeds : Array String) : Array String := Id.run do
  let mut seen := #[]
  let mut todo := seeds
  for _ in [:g.cat.order.size+1] do
    if todo.isEmpty then break
    let mut next := #[]
    for name in todo do
      if seen.contains name || !(carrier (.message name) matches .msg ..) then continue
      let some plan := g.plans.messages[name]? | continue
      seen := seen.push name
      for f in plan.fields do
        if let .msg n _ := (projection f.source).ty.element then next := next.push n
        if let .msg n _ := (projection f.source).ty then next := next.push n
    todo := next
  return seen

def imports (g : File) : Array String := Id.run do
  let mut imports := #[protoModule g.cfg.modules.base g.path]
  let svc := g.desc.service.flatMap (·.method)
  let inputs := if g.cfg.grpc then svc.map (fun m => fullName (m.input_type.getD "")) else #[]
  let names := g.reachable (g.locals ++ inputs)
  let mut all := names
  for n in names do
    let some p := g.plans.messages[n]? | continue
    for f in p.fields do
      let t := (projection f.source).ty
      for ty in [t,t.element] do
        if let .enum e := ty then all := all.push e
  for n in all do
    let path := g.pathOf n
    if path == g.path || !g.sees path then continue
    let some m := g.modules path | continue
    for name in [protoModule m.base path, protoModule m.valid path] do
      unless imports.contains name do imports := imports.push name
  return imports

end File
end Protovalidate.Codegen.Emit
