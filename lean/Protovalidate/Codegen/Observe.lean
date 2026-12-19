module

public meta import Lean
meta import Protovalidate.Schema.Generated

/-! Check the concrete observations in a generated module. Only the
descriptor-specific data are printed by the plugin. Each projection is
checked once against both the actual object and its absent default. -/

public meta section
namespace Protovalidate.Codegen
open Lean Lean.Elab.Command Cel.Source
open Protovalidate.Schema

private abbrev Term := TSyntax `term

private def instanceDecl (owner : Ident) (suffix : String) (isLocal : Bool) (type value : Term) :
    CommandElabM Unit := do
  let n := mkIdent (owner.getId.str suffix)
  if isLocal then elabCommand (← `(meta local instance $n:ident : $type := $value))
  else elabCommand (← `(meta instance $n:ident : $type := $value))

-- A contextual marker leaves `imported` available as a protobuf field name.
-- The slot getter below is atomic so it cannot consume the marker.
elab "pv_enum " owner:ident " : " base:ident owned:(&"imported")? : command => do
  instanceDecl owner "schemaReflect" owned.isSome (← `(Reflect $base))
    (← `(⟨fun x => .signed x.toInt32.toInt⟩))
  instanceDecl owner "schemaProjection" owned.isSome (← `(Compiler.Projection $base Int64))
    (← `(⟨fun x => x.toInt32.toInt64, fun x => by simp [reflect, Reflect.reflect]⟩))

elab "pv_object " owner:ident " : " base:ident tag:str owned:(&"imported")? : command => do
  let member := fun s => mkIdent (owner.getId.str s)
  let defaults := member "schemaDefaultField"
  let law := member "SchemaDefaults"
  let value := member "schemaValue"
  elabCommand (← `(@[expose] meta def $(member "schemaName") : String := $tag))
  elabCommand (← `(class $law (native : Primitives.Native) : Prop where
    field : ∀ name, native.defaultField $tag name = $defaults name))
  instanceDecl owner "schemaReflect" owned.isSome (← `(Reflect $base)) (← `(⟨$value⟩))
  instanceDecl owner "schemaObject" owned.isSome (← `(Object $base)) (← `({
    name := $tag
    empty := {}
    defaults := $defaults
    shape := by
      intro x
      change ∃ fs, $value x = _
      rw [$value:ident]
      exact ⟨_, rfl⟩ }))
  let inst := member "schemaDefaultsInstance"
  let field := mkIdent (law.getId.str "field")
  -- A downstream path through this owner can still use its default law.
  elabCommand (← `(meta instance $inst:ident (native : Primitives.Native) [$law native] :
    Object.Defaults native $base := ⟨$field⟩))

elab "pv_slot " owner:ident idx:num key:str "(" x:ident " : " base:ident ") "
    present:term ", " observed:term ", " kind:ident "(" output:term ") " get:term:max
    owned:(&"imported")? : command => do
  let member := fun s => mkIdent (owner.getId.str (s ++ toString idx.getNat))
  let value := mkIdent (owner.getId.str "schemaValue")
  let defaults := mkIdent (owner.getId.str "schemaDefaultField")
  let slot := member "schemaSlot"
  let accessor ← `(fun input : Option $base => let $x := input.getD {}; $get)
  let contents ← if kind.getId == `single then
      `(fun input : Option $base => reflect ((input.map (fun $x => $get)).getD (Float.ofBits 0)))
    else `(fun input : Option $base => let $x := input.getD {}; $observed)
  instanceDecl owner ("schemaSlot" ++ toString idx.getNat) owned.isSome
    (← `(Object.Slot $base $key)) (← `({
      present := fun input : Option $base => match input with | none => false | some $x => $present
      contents := $contents
      valid := by
        intro $x:ident
        change ($value $x).field? $key = _
        rw [$value:ident]
        first
        | rfl
        | (simp [Value.field?, List.find?, reflect, Reflect.reflect, List.attach_map_val]
           try split <;> simp_all)
      missing := by first | rfl | simp [Object.defaults, Object.empty, $defaults:ident,
        reflect, Reflect.reflect, show (default : ByteArray) = ByteArray.empty from rfl] }))
  let found := member "schemaFound"
  elabCommand (← `(theorem $found ($x : $base) :
      (reflect $x).field? $key = some ($present,$observed) := ($slot).valid $x))
  let has := member "schemaHas"
  let select := member "schemaSelect"
  elabCommand (← `(theorem $has (native : Primitives.Native) ($x : $base) :
      Cel.Source.select native ($value $x) $key true = .ok (.boolean $present) :=
    Object.Slot.select (s := $slot) native true $x))
  let proof ← `(Object.Slot.select (s := $slot) native false $x)
  if kind.getId == `leaf || kind.getId == `single then
    let read ← if kind.getId == `single then
        `(fun input : Option $base => (input.map (fun $x => $get)).getD (Float.ofBits 0))
      else pure accessor
    let leaf := member "schemaLeaf"
    instanceDecl owner ("schemaLeaf" ++ toString idx.getNat) owned.isSome
      (← `(Object.Leaf $base $key $output)) (← `(⟨$read, fun _ => rfl⟩))
    elabCommand (← `(theorem $select (native : Primitives.Native) ($x : $base) :
        Cel.Source.select native ($value $x) $key false = .ok (reflect $get) :=
      Eq.trans $proof (congrArg Except.ok (($leaf).correct (some $x)))))
  else
    elabCommand (← `(theorem $select (native : Primitives.Native) ($x : $base) :
        Cel.Source.select native ($value $x) $key false = .ok $observed := $proof))
    if kind.getId == `branch then
      instanceDecl owner ("schemaBranch" ++ toString idx.getNat) owned.isSome
        (← `(Object.Branch $base $key $output))
        (← `(⟨$accessor, fun _ => Object.branch _⟩))
    else unless kind.getId == `entries do throwError "unrecognized projection {kind}"

end Protovalidate.Codegen
