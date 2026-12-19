module

public import Protovalidate.Codegen.Standard
public import Protovalidate.Codegen.CelCheck
import Protovalidate.Codegen.Arguments

namespace Protovalidate.Codegen
open google.protobuf

public def ruleName (id : String) (i : Nat) : String := Id.run do
  let s := id.map fun c => if c.isAlphanum then c else '_'
  if s.isEmpty || s == "_" then return s!"rule_{i}"
  if s.toList.head?.any (·.isDigit) then return "rule_" ++ s
  return s

public def checkChain (n : Nat) : Except String Unit := do
  if n > 64 then throw s!"too many constraints ({n}, maximum 64)"

public structure Custom where
  id : String
  message : String
  source : Schema.CelRule
  checked : CEL.Checked

private def constraints (ctx : CEL.Context) (rules : OptionValue) (policy := false) :
    Except String (Array Custom) := do
  let mut rows := (rules.all "cel").map fun v => (v.string "id",v.string "message",v.string "expression")
  for s in rules.all "cel_expression" do
    let .text e := s | throw "expected cel_expression text"
    rows := rows.push (e,"",e)
  let mut result := #[]
  let mut names : Table String := {}
  if policy then checkChain rows.size
  for (id,msg,text) in rows do
    if policy then
      if (trimSpace id).isEmpty then throw "CEL constraint id must be non-empty"
      if result.any (fun (r : Custom) => r.id == id) then
        throw s!"duplicate CEL constraint id {CEL.quote id}"
      let name := ruleName id result.size
      if let some prev := names[name]? then
        throw s!"CEL constraint ids {CEL.quote prev} and {CEL.quote id} both normalize to {name}"
      names := names.insert name id
    if (trimSpace text).isEmpty then throw s!"CEL constraint {CEL.quote id} has an empty expression"
    let blame := (s!"CEL constraint {CEL.quote id}: " ++ ·)
    let ast ← (CEL.parse text).mapError blame
    let expr ← (CEL.check ctx ast).mapError blame
    unless expr.ty == .bool do throw s!"CEL constraint {CEL.quote id}: expected boolean, got {expr.ty}"
    result := result.push ({ id, message := msg, source := ⟨text,ast,CEL.depth ast⟩, checked := expr } : Custom)
  return result

public structure Checks where
  required : Bool := false
  ignore : Schema.Ignore := .unspecified
  standard : Option StandardPlan := none
  custom : Array Custom := #[]

public def Checks.count (r : Checks) :=
  r.custom.size + ((r.standard.map (·.ids.length)).getD 0)

public structure FieldPlan where
  source : Schema.Field
  checks : Checks
  items : Array (String × Checks) := #[]
  child : Option String := none

public def FieldPlan.hasRules (f : FieldPlan) :=
  (f.source.required && f.source.ignore != .always) || f.checks.count > 0 ||
    f.items.any (·.2.count > 0)

public structure Selection where
  fields : List String
  required : Bool

public structure MessagePlan where
  info : MessageInfo
  fields : Array FieldPlan
  custom : Array Custom
  selections : Array Selection
  requiredOneofs : Array String

public def MessagePlan.hasRules (m : MessagePlan) :=
  !m.custom.isEmpty || !m.selections.isEmpty || !m.requiredOneofs.isEmpty || m.fields.any (·.hasRules)

public structure MethodPlan where
  name : String
  desc : MethodDescriptorProto
  input : String
  policy : Option (Array Custom)

public structure Analysis where
  messages : Table MessagePlan
  /-- Children precede parents. Only constrained messages need validators. -/
  validated : Array String
  methods : Array MethodPlan

namespace Catalog

private def checks (cat : Catalog) (opts : OptionValue) (ty : CEL.Ty) : Except String Checks := do
  let mode ← opts.ignoreMode
  let required := opts.flag "required"
  if mode == .always then return { required, ignore := mode }
  return { required, ignore := mode, standard := ← opts.standard cat ty
           custom := ← constraints (cat.context ty) opts }

private def fieldPlan (cat : Catalog) (m : MessageInfo) (f : FieldDescriptorProto) :
    Except String FieldPlan := do
  let opts := (← cat.annotation .field (f.options.getD default).«Unknown.Fields»).getD default
  let source ← cat.schemaField m f opts
  let ty := (projection source).ty
  let checks ← cat.checks opts ty
  if checks.ignore == .always then return { source, checks }
  let mut items := #[]
  let mut skip := false
  for (group,name,elem) in [("repeated","items",ty.element),("map","keys",ty.iterator),
                              ("map","values",ty.element)] do
    if let some item := (opts.get? group).bind (·.get? name) then
      if item.ignore == 3 then
        if name != "keys" then skip := true
      else
        if elem matches .msg .. | .duration | .timestamp then
          throw s!"unsupported {group}.{name} on message elements"
        if item.has "repeated" || item.has "map" then throw "nested container annotations"
      items := items.push (name,← cat.checks item elem)
  let inner := match source.cardinality with
    | .map _ v => v
    | _ => source.kind
  let child := if skip then none else match inner with
    | .message name => some name
    | _ => none
  return {source,checks,items,child}

private def messagePlan (cat : Catalog) (m : MessageInfo) : Except String MessagePlan := do
  let proto3 := cat.syntaxOf m == "proto3"
  discard <| Protobuf.Codegen.Analyze.message proto3 (fun _ => false) (m.name.splitOn ".") m.desc
  let opts := (← cat.annotation .message (m.desc.options.getD default).«Unknown.Fields»).getD default
  let mut selections := #[]
  for rule in opts.all "oneof" do
    let mut names := #[]
    for v in rule.all "fields" do
      let .text name := v | throw "invalid message oneof"
      if (m.field? name).isNone then throw s!"message oneof references unknown field {name}"
      if names.contains name then throw s!"message oneof repeats field {name}"
      names := names.push name
    if names.isEmpty then throw "empty message oneof"
    selections := selections.push (⟨names.toList,rule.flag "required"⟩ : Selection)
  let custom ← constraints (cat.context (.nominal m.name)) opts
  let mut requiredOneofs := #[]
  for o in m.desc.oneof_decl do
    if let some rules ← cat.annotation .oneof (o.options.getD default).«Unknown.Fields» then
      if rules.flag "required" then
        let some name := o.name | throw "missing oneof name"
        unless m.desc.field.any (fun f => ((m.oneof? f).bind (·.name)) == some name) do
          throw s!"no real oneof {name}"
        requiredOneofs := requiredOneofs.push name
  let fields ← m.desc.field.mapM fun f =>
    (cat.fieldPlan m f).mapError (s!"field {f.name.getD "?"}: " ++ ·)
  return {info := m, fields, custom, selections, requiredOneofs}

private def methodPlan (cat : Catalog) (cfg : Config) (name : String)
    (desc : MethodDescriptorProto) : Except String MethodPlan := do
  let input := fullName (desc.input_type.getD "")
  discard <| cat.message input
  discard <| cat.message (desc.output_type.getD "")
  let some opts ← cat.annotation .method (desc.options.getD default).«Unknown.Fields»
    | return ⟨name,desc,input,none⟩
  unless opts.flag "require_authenticated" do
    throw "pb64.authz.v1.method requires require_authenticated: true"
  unless cfg.grpc do throw "pb64.authz.v1.method requires lean_protovalidate_grpc_library"
  if desc.client_streaming.getD false then
    let shape := if desc.server_streaming.getD false then "bidirectional" else "client"
    throw s!"method authorization does not support {shape}-streaming RPCs"
  discard <| cat.message "pb64.authz.v1.Principal"
  let policy ← constraints (cat.context (.msg "$policy") input) opts true
  return ⟨name,desc,input,some policy⟩

private def methods (cat : Catalog) (cfg : Config) : Except String (Array MethodPlan) := do
  let mut out := #[]
  for file in cat.targets do
    let some fd := cat.files[file]? | throw s!"unknown target {file}"
    for svc in fd.service do
      let parent := qualify (fd.package.getD "") (svc.name.getD "")
      for desc in svc.method do
        let name := qualify parent (desc.name.getD "")
        let plan ← (cat.methodPlan cfg name desc).mapError (s!"{file}: method {name}: " ++ ·)
        if cfg.grpc then out := out.push plan
  return out

/-- Compute the transitive closure even for public streams and imports
without validator targets. Edges to ignored children have already been
removed. Each nonterminal round adds at least one previously unseen node. -/
private def reachable (cat : Catalog) (roots : Array String) :
    Except String (Table MessagePlan) := do
  let mut plans : Table MessagePlan := {}
  let mut todo := roots
  for _ in [:cat.messages.size+1] do
    let mut next := #[]
    for name in todo do
      if plans.contains name then continue
      let m ← cat.message name
      let p ← (cat.messagePlan m).mapError (s!"{m.file}: message {m.name}: " ++ ·)
      plans := plans.insert name p
      next := next ++ p.fields.filterMap (·.child)
    if next.isEmpty then return plans
    todo := next
  throw "unresolved message graph"

private def dependencies (plans : Table MessagePlan) (name : String) :=
  ((plans[name]?.map (·.fields)).getD #[]).filterMap (·.child)

private def orderPlans (names : Array String) (plans : Table MessagePlan) :
    Except String (Array String) := do
  let mut required := names.filter (fun n => plans[n]?.any (·.hasRules))
  for _ in [:plans.size] do
    let parents := names.filter fun n =>
      !required.contains n && (dependencies plans n).any required.contains
    if parents.isEmpty then break
    required := required ++ parents
  let mut order := #[]
  for _ in [:required.size] do
    let some next := required.find? fun n =>
      !order.contains n && (dependencies plans n).all (fun c => !required.contains c || order.contains c)
      | throw "recursive validated message cycle"
    order := order.push next
  return order

/-- An ignored edge has no validation dependency. The child can still be
read by CEL, so retain its protobuf shape without analyzing its annotations. -/
private def observationClosure (cat : Catalog) (plans : Table MessagePlan) :
    Except String (Table MessagePlan) := do
  let mut all := plans
  let mut todo := plans.values.toArray
  for _ in [:cat.messages.size+1] do
    let mut next := #[]
    for p in todo do
      for f in p.fields do
        let t := (projection f.source).ty
        let .msg n _ := (if t matches .seq .. | .map .. then t.element else t) | continue
        if all.contains n then continue
        let info ← cat.message n
        let fields ← info.desc.field.mapM fun d => do
          return {source := ← cat.schemaField info d default, checks := {} : FieldPlan}
        let shape : MessagePlan := ⟨info,fields,#[],#[],#[]⟩
        all := all.insert n shape
        next := next.push shape
    if next.isEmpty then return all
    todo := next
  throw "unresolved observation graph"

public def analyze (cat : Catalog) (cfg : Config) : Except String Analysis := do
  cat.checkPredefined
  let covered (path : String) := cat.targets.contains path || cfg.imports.contains path
  let rpc ← cat.methods cfg
  let roots := cat.order.filter fun name =>
    cat.messages[name]?.any fun m => covered m.file && !m.isMapEntry
  let plans ← cat.reachable (roots ++ rpc.map (·.input))
  let validated ← orderPlans cat.order plans
  let mut missing : Table (Array String) := {}
  for name in validated do
    let m ← cat.message name
    let mut files := if covered m.file then #[] else #[m.file]
    for child in dependencies plans name do
      for path in missing.getD child #[] do
        unless files.contains path do files := files.push path
    missing := missing.insert name files
  for method in rpc do
    let files := missing.getD method.input #[]
    unless files.isEmpty do
      let paths := String.intercalate ", " files.toList.mergeSort
      throw s!"method {method.name}: input {method.input} requires validated Lean types from {paths}; add to valid_deps"
  for n in roots do
    let some p := plans[n]? | throw s!"missing plan {n}"
    for f in p.fields do
      if let some child := f.child then
        let m ← cat.message child
        if !covered m.file && validated.contains child then
          throw s!"field {n}.{f.source.name} requires validation of {child}; add {m.file} to valid_deps"
  return {messages := ← cat.observationClosure plans, validated, methods := rpc}

end Catalog
end Protovalidate.Codegen
