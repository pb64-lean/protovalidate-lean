module

public meta import Protovalidate.Codegen.VerifyField
meta import Protovalidate.Schema.Generated

/-! A record rebuilt from the field proofs alone, before any dependent
message constraints are assumed. This direction matters for completeness. -/

public meta section
namespace Protovalidate.Codegen.Verify
open Lean Lean.Elab.Command Schema

def projection (h key : Ident) := mkIdent (h.getId ++ key.getId)

elab "pv_rebuild " owner:ident schema:(ident)? "(" b:ident " : " base:term ")"
    "[" ids:ident,* "]" "[" types:term,* "]" "(" rebuilt:term ")"
    "[" required:ident,* "]" "[" groups:term,* "]" "[" nested:ident,* "]" : command => do
  let api := fun s => mkIdent (owner.getId.str s)
  let build := api "ofPred"
  let forget := api "toBase"
  let valid := api "ValidPred"
  let member := fun s => mkIdent ((schema.getD owner).getId.str s)
  let value := member "schemaValue"
  let restore := member "schemaRebuild"
  let same := member "schema_rebuild"
  let obs := member "schema_observe_ofPred"
  let requiredPred := member "schemaRequiredPresence"
  let h := mkIdent `valid
  let laws := nested.getElems
  let mut params := #[]
  let mut args := #[]
  let mut requiredType ← `(True)
  let mut requiredProof ← `(True.intro)
  unless ids.getElems.size == types.getElems.size do throwError "missing construction proof type"
  for key in ids.getElems, t in types.getElems do
    params := params.push (← `(bracketedBinder| ($key : $t)))
    args := args.push (projection h key)
  for key in required.getElems.reverse do
    let some i := ids.getElems.findIdx? (·.getId == key.getId) | throwError "unknown presence {key}"
    requiredType ← `($(types.getElems[i]!) ∧ $requiredType)
    requiredProof ← `(And.intro $(projection h key) $requiredProof)
  elabCommand (← `(@[expose] meta def $requiredPred ($b : $base) : Prop := $requiredType))
  elabCommand (← `(theorem $(member "schema_required_presence") ($b : $base) ($h : $valid $b) :
      $requiredPred $b := $requiredProof))
  elabCommand (← `(@[expose] noncomputable def $restore ($b : $base) $params:bracketedBinder* : $base :=
    $rebuilt))
  let xs := ids.getElems
  -- The object equality is a conjunction of field equalities. Peel off
  -- one whole sum before splitting its constructors, leaving the tail
  -- untouched. Only this sum's dependent hypotheses must be generalized.
  -- Erased record projections may only be definitionally equal. Discharge
  -- such slots before counting off the arms of the next checked sum.
  let skip ← `(tactic| repeat' apply And.intro rfl)
  let mut parts := skip
  for part in groups.getElems do
    let `(($g, $count:num, [$hs:ident,*], $sum:ident)) := part | throwError "invalid oneof {part}"
    let hs := hs.getElems
    let make := mkIdent (sum.getId.str "ofPred")
    let erase := mkIdent (sum.getId.str "toBase")
    for _ in [1:count.getNat] do
      parts ← `(tactic| ($parts:tactic; apply and_assoc.mp))
    parts ← `(tactic| (
      $parts:tactic
      refine And.intro ?_ ?_
      · revert $hs:ident*
        cases $g:term <;> try (case' some item => cases item)
        all_goals simp [Protovalidate.mapRequired, Protovalidate.mapOption, Protovalidate.getSome,
          Option.any, $make:ident, $erase:ident]
        all_goals intros
        all_goals solve_by_elim only [$[$laws:ident],*]
      $skip:tactic))
  let statement ← `(theorem $same ($b : $base) $params:bracketedBinder* :
      $value ($restore $b $xs:ident*) = $value $b := by
    all_goals rw [$value:ident, $value:ident]
    all_goals simp only [$restore:ident, subtypeOption_value, subtypeRequired_value, getSome_value,
      Restores.optional, Restores.required, Restores.repeated, Option.isSome_map, mapOption_presence,
      Array.isEmpty, Array.size_map, Protovalidate.size_mapArray]
    all_goals try rfl
    all_goals simp only [Cel.Source.Value.object.injEq, List.cons.injEq, true_and]
    all_goals $parts:tactic
    all_goals exact True.intro)
  elabCommand statement
  elabCommand (← `(theorem $obs ($b : $base) ($h : $valid $b) :
      $value ($forget ($build $b $h)) = $value $b := $same $b $args:ident*))
  elabCommand (← `(meta instance $(member "schemaRestores"):ident : Restores $build $forget $value :=
    ⟨$obs⟩))
  elabCommand (← `(noncomputable instance $(member "schemaValidatedReflect"):ident :
      Cel.Source.Reflect $owner := ⟨fun v => $value ($forget v)⟩))

end Protovalidate.Codegen.Verify
