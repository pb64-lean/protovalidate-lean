module

public meta import Lean
public import Protovalidate.Runtime
public import Protovalidate.Codegen.Observe
public import Protovalidate.Codegen.Derive
public import Protovalidate.Codegen.VerifyStandard
public import Protovalidate.Codegen.Bridge

/-! Common consequences of an evidence-carrying decision. The generated
module only supplies the decision and its proof-taking constructor. -/

public meta section
namespace Protovalidate.Codegen
open Lean Lean.Elab.Command

elab "derive_validator " name:ident " for " base:ident decode:(" with_decoder")? : command => do
  let member := fun n => mkIdent (name.getId.str n)
  let pred := member "ValidPred"
  let check := member "checkPred"
  let build := member "ofPred"
  let validate := member "validate"
  elabCommand (← `(def $validate (b : $base) : Except Violation $name :=
    ($check b).toExcept ($build b)))
  elabCommand (← `(instance $(member "instDecidableValidPred"):ident :
      (b : $base) → Decidable ($pred b) := fun b => ($check b).toDecidable))
  elabCommand (← `(theorem $(member "validate_sound") {b : $base} {v : $name}
      (h : $validate b = .ok v) : $pred b := Decision.pred_of_toExcept_ok h))
  elabCommand (← `(theorem $(member "validate_complete") {b : $base}
      (h : $pred b) : ($validate b).isOk := Decision.toExcept_isOk h))
  if decode.isSome then
    let decoder := mkIdent (base.getId.str "decode")
    let read := member "decodeValid"
    elabCommand (← `(def $read (bytes : ByteArray) : Except String $name :=
      decodeThenValidate $decoder $validate bytes))
    elabCommand (← `(theorem $(member "decodeValid_sound") {bytes : ByteArray} {v : $name}
        (h : $read bytes = .ok v) :
        ∃ b, $decoder bytes = .ok b ∧ $validate b = .ok v := decodeThenValidate_sound h))

end Protovalidate.Codegen
