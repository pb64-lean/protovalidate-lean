module

public import Protovalidate.Codegen.Analysis

/-! Assemble the original rule tree independently of lowering. In particular,
a CEL atom stores its parsed input even if type checking inserted a coercion.
Validated dependencies have already been ordered by the analysis. -/

namespace Protovalidate.Codegen
open Schema

private def conjunction (xs : List MessageRules) : MessageRules := xs.foldr .and .pass

private def celRules (custom : Array Custom) : List MessageRules :=
  custom.toList.map fun c => .atom (.cel c.source)

private def Checks.contents (c : Checks) (children : List MessageRules) : MessageRules :=
  if c.ignore == .always then .pass else
  conjunction (c.standard.toList.map (fun s => .atom (.standard s.source)) ++
    celRules c.custom ++ children)

private def FieldPlan.rules (f : FieldPlan) (members : List String)
    (children : Table MessageRules) : MessageRules :=
  let nested := (f.child.bind (children[·]?)).toList
  let item (key : String) (child : List MessageRules) : MessageRules :=
    let c := ((f.items.find? (·.1 == key)).map Prod.snd).getD {}
    .item c.ignore c.required (c.contents child)
  let d := f.source.inMessageOneof members
  let body := f.checks.contents (match d.cardinality with
    | .singular => nested
    | .repeated => [.each (item "items" nested)]
    | .map .. => [.keys (item "keys" []), .values (item "values" nested)])
  if !d.hasPresence && d.cardinality == .singular && (d.kind == .double || d.kind == .float)
    then .implicitField d body else .field d body

public def MessagePlan.rules (m : MessagePlan) (children : Table MessageRules) : MessageRules :=
  let members := m.selections.toList.flatMap (·.fields)
  let selections := m.selections.toList.map (fun s => Rules.oneof s.fields s.required)
  let groups := m.info.desc.oneof_decl.toList.filterMap fun o => do
    let name ← o.name
    let fields := m.fields.toList.filterMap fun f =>
      if f.source.oneof == some name then some f.source.name else none
    guard (!fields.isEmpty)
    return Rules.oneof fields (m.requiredOneofs.contains name)
  let fields := m.fields.toList.map fun f => f.rules members children
  .message m.info.name (conjunction (selections ++ groups ++ fields ++ celRules m.custom))

public def Analysis.schemas (a : Analysis) : Except String (Table MessageRules) := do
  let mut validated : Table MessageRules := {}
  for name in a.validated do
    let some m := a.messages[name]? | throw s!"missing message plan {name}"
    for f in m.fields do
      if let some n := f.child then
        if a.validated.contains n && !validated.contains n then throw s!"unresolved schema {n}"
    validated := validated.insert name (m.rules validated)
  let mut all := validated
  for (name,m) in a.messages do
    unless validated.contains name do all := all.insert name (m.rules validated)
  return all

end Protovalidate.Codegen
