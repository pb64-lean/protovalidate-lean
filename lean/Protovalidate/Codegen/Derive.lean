module

public import Protovalidate.Codegen.Elaborate
public meta import Protobuf.Codegen.Model

/-! Resolve CEL fields against the actual imported protobuf type. This
second check needs no serialized type environment or suggested tactics. -/

public meta section
namespace Protovalidate.Codegen.CEL
open Lean Elab.Command

private def fieldType (env : Environment) : Nat → Expr → Except String Ty
  | 0,_ => throw "excessive protobuf nesting"
  | fuel+1,expr => do
    let some n := expr.getAppFn.constName? | throw "expected a concrete protobuf carrier"
    if let some t := Ty.scalar? n then return t
    match n with
    | `Array => return .seq (← fieldType env fuel expr.appArg!)
    | `Std.HashMap | `Protobuf.RecursiveMap =>
      let k :: v :: _ := expr.getAppArgs.toList | throw "incomplete map field"
      return .map (← fieldType env fuel k) (← fieldType env fuel v)
    | _ =>
      let name := n.toString
      -- A message can have projections named after both enum helpers.
      if isStructure env n then return .msg name (some n)
      if let some (.inductInfo _) := env.find? n then
        if env.contains (n.str "toInt32") && env.contains (n.str "fromInt32") then return .enum name
      throw s!"unsupported protobuf carrier {name}"

private def lookupField (env : Environment) (parent key : String) : Except String Field := do
  let name := Protobuf.Codegen.sanitizeFieldName key
  let owner := parent.toName
  if (getStructureFields env owner).contains (.mkSimple name) then
    let some p := env.find? (owner.str name) | throw s!"missing getter {parent}.{key}"
    let e := p.type.getForallBody
    let optional := e.isAppOf `Option
    let ty ← fieldType env 4 (if optional then e.appArg! else e)
    -- Direct storage can be proto3 implicit or proto2 required. The slot's
    -- checked presence function resolves the distinction for has().
    return {name, ty, optional, implicitPresence := !optional, protobuf := true}
  for field in getStructureFields env owner do
    let some p := env.find? (owner ++ field) | continue
    let e := p.type.getForallBody
    if !e.isAppOf `Option then continue
    let some group := e.appArg!.constName? | continue
    -- A proto3 optional enum can have a nullary constructor named
    -- exactly like an arm of a later oneof.
    if group != owner.str (field.getString! ++ "_Type") then continue
    let some (.ctorInfo c) := env.find? (group.str name) | continue
    let .forallE _ payload result _ := c.type | continue
    unless c.numParams == 0 && c.numFields == 1 && result.isConstOf group do continue
    let ty ← fieldType env 4 payload
    let some (.inductInfo group) := env.find? group | continue
    return {name, ty, oneof := some field.getString!, soleArm := group.ctors.length == 1, protobuf := true}
  throw s!"no protobuf field {parent}.{key}"

elab "pv_cel " name:ident "(" input:term ") " raw:str "[" defaults:ident,* "]" : command => do
  let env ← getEnv
  let type ← liftTermElabM do instantiateMVars (← Elab.Term.elabType input)
  let .ok root := fieldType env 4 type | throwError "invalid rule input {input}"
  let ctx : Context := {root, field := lookupField env}
  let .ok original := parse raw.getString | throwError "invalid CEL {raw}"
  let native := mkIdent `native
  let extra ← defaults.getElems.mapM fun d => `(bracketedBinder| [$d $native])
  Proof.declare name input ctx original extra raw.getString

end Protovalidate.Codegen.CEL
