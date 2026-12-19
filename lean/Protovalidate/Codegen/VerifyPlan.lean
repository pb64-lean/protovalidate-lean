module

public meta import Protovalidate.Codegen.VerifyField
meta import Protovalidate.Schema.Generated

/-! Join each projected field exactly once in the order of the original
schema. Real oneofs have two independent obligations: the choice and the
payload of the chosen constructor. -/

public meta section
namespace Protovalidate.Codegen.Verify
open Lean Lean.Elab.Command Schema

private def verify (name : Ident) (b : Ident) (tactic : TSyntax `tactic) : CommandElabM Unit := do
  let inst := mkIdent (name.getId.appendAfter "Verified")
  elabCommand (← `(meta instance $inst:ident (native : Cel.Source.Primitives.Native) :
      Check.Verified native $name := by
    constructor
    intro $b:ident
    constructor
    simp only [$name:ident, MessageRules.Accepts, Rules.accepts_oneof_iff]
    $tactic:tactic))

elab "pv_selection " name:ident "(" b:ident " : " base:term ")"
    "[" names:str,* "]" required:ident "[" found:ident,* "]" "(" p:term ")"
    "(" target:term ")" mode:ident : command => do
  let ds := found.getElems
  let fields := names.getElems
  elabCommand (← `(@[expose] meta def $name : Check $base :=
    ⟨.oneof [$fields,*] $required, fun $b => $p⟩))
  let finish ← if mode.getId == `group then `(tactic| (
      simp only [List.pairwise_cons, List.forall_mem_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
        exists_eq_left, Check.present_pair, $[$ds:ident],*]
      cases $target:term with
      | none => simp
      | some y => cases y <;> simp [Option.any]))
    else `(tactic| (
      simp only [List.pairwise_cons, List.forall_mem_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or,
        exists_eq_left, Check.present_pair, $[$ds:ident],*]
      simp [List.exists_mem_cons, Option.any, and_assoc, and_left_comm, and_comm]))
  verify name b finish

elab "pv_arms " name:ident "(" b:ident " : " base:term ")" "(" target:term ")"
    "(" p:term ")" "[" parts:ident,* "]" "[" defs:ident,* "]" : command => do
  let mut all ← `(True)
  let tests := parts.getElems
  let ds := defs.getElems
  for t in tests.reverse do all ← `(($t).pred $b ∧ $all)
  elabCommand (← `(theorem $name ($b : $base) : $p ↔ $all := by
    simp only [$[$tests:ident],*]
    cases $target:term with
    | none => simp
    | some y => cases y <;> simp [$[$ds:ident],*]))

elab "pv_plan " owner:ident "(" b:ident " : " base:term ")" mode:ident "[" classes:term,* "]"
    "[" parts:ident,* "]" "[" arms:ident,* "]" : command => do
  let ctx ← context mode classes.getElems
  let member := fun s => mkIdent (owner.getId.str s)
  let n := ctx.native
  let raw := member "schemaPred"
  let program := member "schemaProgram"
  let rules := member "schemaRules"
  let steps := parts.getElems
  let groups := arms.getElems
  let mut body ← `(Check.pass)
  let mut proof ← `(inferInstanceAs (Check.Verified $n (@Check.pass $base)))
  for t in steps.reverse do
    body ← `(Check.and $t $body)
    proof ← `(Check.join $t $proof)
  elabCommand (← `(@[expose] meta def $program : Check $base :=
    .message (Object.name $base) $body))
  elabCommand (← `(@[expose] meta def $rules : MessageRules := ($program).source))
  let instances := ctx.instances
  elabCommand (← `(meta instance $(member "schemaProgramVerified"):ident ($n : Cel.Source.Primitives.Native)
      $instances:bracketedBinder* : Check.Verified $n $program := by
    unfold $program:ident
    exact Check.wrap $proof))
  let first ← if groups.isEmpty then `(tactic| unfold $raw:ident) else
    `(tactic| simp only [$raw:ident, $[$groups:ident],*])
  elabCommand (← `(theorem $(member "schema_program_pred") ($b : $base) :
      $raw $b ↔ ($program).pred $b := by
    $first:tactic
    simp only [$program:ident, Check.message, Check.and, Check.pass, $[$steps:ident],*]
    all_goals try simp only [implies_true, forall_const]
    all_goals pv_permute))

end Protovalidate.Codegen.Verify
