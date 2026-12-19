module

public meta import Protovalidate.Codegen.Rebuild
public meta import Protovalidate.Codegen.VerifyPlan
meta import Protovalidate.Schema.Generated

/-! Transport dependent conjuncts across erasure in both directions. This
step uses only the equality of observations and the CEL compiler theorem.
No recognizer hypothesis for a child's standard rules is needed here. -/

public meta section
namespace Protovalidate.Codegen.Verify
open Lean Lean.Elab.Command Schema

private def transport (n : Ident) (proof : Ident → CommandElabM Term) (spec : Term) :
    CommandElabM (Name × Term) := do
  let `(($key:ident, $xs, $owner, $elems:ident, $guard:ident, $check)) := spec
    | throwError "invalid array contract {spec}"
  let (child,schema) ← match owner with
    | `($type:ident) => pure (type,type)
    | `(($type:ident, $scope:ident)) => pure (type,scope)
    | _ => throwError "invalid array element {owner}"
  let build := mkIdent (child.getId.str "ofPred")
  let erase := mkIdent (child.getId.str "toBase")
  let h ← proof elems
  let empty ← `(Check.empty $build $erase $xs $h)
  let stable := mkIdent (schema.getId.str "schemaRestores")
  let congr ← `(Check.restored $n $build $erase $xs $h $check (s := $stable))
  let law ← match guard.getId with
    | `requiredOnly => `(not_congr $empty)
    | `required => `(and_congr (not_congr $empty) $congr)
    | `ignoreZero => `(or_congr $empty $congr)
    | _ => pure congr
  return (key.getId,law)

/-- Equality is checked for every inhabitant, independently of all
validation hypotheses. This includes the absent and wrong-arm cases. -/
elab "pv_view " law:ident "(" x:ident " : " ty:term ")" mode:ident "[" defs:ident,* "]"
    "(" lhs:term ")" "(" rhs:term ")" : command => do
  let split ← if mode.getId == `group then
      `(tactic| (cases $x:ident; case' some value => cases value))
    else `(tactic| cases $x:ident)
  let defs := defs.getElems
  elabCommand (← `(theorem $law ($x : $ty) : $lhs = $rhs := by
    $split:tactic
    all_goals first
      | rfl
      | (simp [$[$defs:ident],*]
         repeat' first | rfl | (split <;> simp_all [Option.getD, ← Option.eq_none_iff_forall_ne_some]))))

private def transportFields (n owner b h : Ident) (names inputs checks : Array Ident)
    (arrays : Array Term) (views : Array Ident) (forward : Bool) : CommandElabM Term := do
  let mut slots := #[]
  let mut rest ← `($h)
  for key in names do
    if forward then slots := slots.push (← `($(projection h key)))
    else
      slots := slots.push (← `(And.left $rest))
      rest ← `(And.right $rest)
  let proof := fun (x : Ident) => do
    let some i := names.findIdx? (·.getId == x.getId) | throwError "unknown fact {x}"
    pure slots[i]!
  let args ← inputs.mapM proof
  let restored := mkIdent (owner.getId.str "schemaRebuild")
  let same := mkIdent (owner.getId.str "schema_rebuild")
  let rules ← arrays.mapM (transport n proof)
  let start := names.size - checks.size
  for key in names, i in [:names.size] do
    let law ← if i ≥ start then do
        let c := checks[i-start]!
        `(Check.congr $n $c (x := $restored $b $args:term*) (y := $b) ($same $b $args:term*))
      else if let some (_,law) := rules.find? (·.1 == key.getId) then pure law
      else continue
    let pr := slots[i]!
    let h ← if i < start || views.isEmpty then
        if forward then `(Iff.mp $law $pr) else `(Iff.mpr $law $pr)
      else if forward then `(Iff.mp $law (by
        have fact := $pr
        try simp only [← Bool.ite_eq_true_distrib, $[$views:ident],*] at fact
        exact fact))
      else `(by
        try simp only [← Bool.ite_eq_true_distrib, $[$views:ident],*]
        exact Iff.mpr $law $pr)
    slots := slots.set! i h
  if forward then slots := slots.push (← `(True.intro))
  if slots.size == 1 && forward then return slots[0]!
  return ← `(⟨$slots,*⟩)

/-- Instantiate every assumption with one backend, including multiple
owners' declarations for a common proto. Duplicate keys therefore require
definitionally equal default lookups. -/
private def witness (schema valid base : Ident) (classes : Array Term) (recognized : Bool) :
    CommandElabM Unit := do
  let member := fun s => mkIdent (schema.getId.str s)
  let backend := member "schemaBackend"
  let fields := member "schemaLookups"
  let mut table ← `(fun _ _ => none)
  for c in classes.reverse do
    let `($decl:ident $_) := c | continue
    let name := decl.getId
    if name.getString! != "SchemaDefaults" then continue
    let schema := mkIdent (name.getPrefix.str "schemaName")
    let defaults := mkIdent (name.getPrefix.str "schemaDefaultField")
    table ← `(fun key => if key = $schema then $defaults else $table key)
  elabCommand (← `(@[expose] meta def $fields : Cel.Source.Compiler.Defaults := $table))
  elabCommand (← `(@[expose] meta def $backend (time : Cel.Timestamp) :=
    Cel.Source.Compiler.backend time $fields))
  let holes ← Array.replicate (classes.size + recognized.toNat) () |>.mapM fun _ => `(?_)
  let law := member "schema_preserves"
  elabCommand (← `(theorem $(member "schema_verified") (time : Cel.Timestamp) (b : $base) :
      $valid b ↔ ($(member "schemaRules")).Accepts ($backend time)
        ($(member "schemaValue") b) := by
    obtain ⟨fp, fc, parse, text, tp, clock, recs, same⟩ :=
      Cel.Source.Compiler.contracts time $fields default
    refine @$law ($backend time) $holes:term* b
    all_goals first | assumption | exact recs.sound | exact ⟨fun _ => rfl⟩))

elab "pv_bridge " owner:ident schema:(ident)? "(" b:ident " : " base:ident ")" mode:ident "[" classes:term,* "]"
    "[" names:ident,* "]" "[" inputs:ident,* "]" "[" checks:ident,* "]" "[" arrays:term,* "]"
    "[" views:ident,* "]" :
    command => do
  let ctx ← context mode classes.getElems
  let schema := schema.getD owner
  let api := fun s => mkIdent (owner.getId.str s)
  let member := fun s => mkIdent (schema.getId.str s)
  let n := ctx.native
  let h := mkIdent `facts
  let valid := api "ValidPred"
  let raw := member "schemaPred"
  let program := member "schemaProgram"
  let rules := member "schemaRules"
  let value := member "schemaValue"
  let check := member "schemaCheck"
  let bridge := member "schema_native_preserves"
  let law := member "schema_preserves"
  let validate := api "validate"
  let native ← context (mkIdent `plain) classes.getElems
  let args := native.params
  let direction := transportFields n schema b h names.getElems inputs.getElems checks.getElems arrays.getElems views.getElems
  elabCommand (← `(theorem $bridge ($n : Cel.Source.Primitives.Native)
      $args:bracketedBinder* ($b : $base) : $valid $b ↔ $raw $b :=
    ⟨fun $h => $(← direction true), fun $h => $(← direction false)⟩))
  let params := ctx.params
  let install := ctx.install
  elabCommand (← `(theorem $law ($n : Cel.Source.Primitives.Native)
      $params:bracketedBinder* ($b : $base) :
      $valid $b ↔ ($rules).Accepts $n ($value $b) := by
    $install:tactic
    exact ($bridge $n $b).trans (($(member "schema_program_pred") $b).trans
      (Check.agrees $n $program $b))))
  let instances := ctx.instances
  let useLaw ← ctx.apply law
  elabCommand (← `(@[expose] meta def $check : Check $base := ⟨$rules,$valid⟩))
  elabCommand (← `(meta instance $(member "schemaVerified"):ident ($n : Cel.Source.Primitives.Native)
      $instances:bracketedBinder* : Check.Verified $n $check := ⟨fun x => ⟨$useLaw x⟩⟩))
  let applyLaw ← if mode.getId == `formats then `($law $n $(mkIdent `recognized)) else `($law $n)
  elabCommand (← `(theorem $(api "validate_source_sound") ($n : Cel.Source.Primitives.Native)
      $params:bracketedBinder* {$b : $base} {v : $owner} (accepted : $validate $b = .ok v) :
      ($rules).Accepts $n ($value $b) :=
    ($applyLaw $b).mp ($(api "validate_sound") accepted)))
  elabCommand (← `(theorem $(api "validate_source_complete") ($n : Cel.Source.Primitives.Native)
      $params:bracketedBinder* {$b : $base} (accepted : ($rules).Accepts $n ($value $b)) :
      ($validate $b).isOk :=
    $(api "validate_complete") (($applyLaw $b).mpr accepted)))

  witness schema valid base classes.getElems (mode.getId == `formats)

end Protovalidate.Codegen.Verify
