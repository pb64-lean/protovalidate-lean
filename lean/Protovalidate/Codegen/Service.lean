module

public import Protovalidate.Codegen.Model

/-! Assemble the authorized service in one registry preflight. Validation
of public input streams stays lazy, one message per pull. -/
namespace Protovalidate.Codegen.Emit
open CEL

private def principal := "_root_.pb64.authz.v1.Valid.Principal"

private def policy (name input : String) (refined : Bool) (rules : Array Custom) : Gen Unit := do
  let pred := name ++ "Policy"
  let check := name ++ "CheckPolicy"
  let validate := name ++ "ValidatePolicy"
  let params := s!"(principal : {principal}) (request : {input})"
  let views : Views := [("principal",⟨"principal.toBase","true",none⟩),
    ("request",⟨if refined then "request.toBase" else "request","true",none⟩)]
  let mut taken := ["principal","request"] ++ structureNames
  let mut fields := #[]
  if rules.isEmpty then line s!"abbrev {pred} {params} : Prop := True"
  else
    line s!"structure {pred} {params} : Prop where"
    for r in rules, i in [:rules.size] do
      let n := fresh taken (ruleName r.id i)
      -- The guard proposition is part of the public policy evidence type.
      let p := (← translate r.checked "x" "now" taken views (directGuards := true)).code.yes
      line s!"  {ident n} : {p}"
      taken := n :: taken
      fields := fields.push (ident n,p,r)
  line s!"\ndef {check} {params} : Protovalidate.Decision ({pred} principal request) :="
  for (n,p,r) in fields, i in [:fields.size] do
    line s!"  Protovalidate.Decision.step (q := {p})"
    line s!"    (if h : {p} then .ok h else .fail h {customError "" r}) (·.{n}) fun h{i} =>"
  let proof := if rules.isEmpty then "True.intro" else tuple ((List.range fields.size).map fun i => s!"h{i}")
  line s!"  .ok {proof}\n"
  line s!"def {validate} {params} :"
  line s!"    Except Protovalidate.Violation (Protovalidate.Authz.Evidence ({pred} principal request)) :="
  line s!"  ({check} principal request).toExcept Protovalidate.Authz.Evidence.mk\n"
  line ("theorem " ++ validate ++ "_sound {principal request evidence}")
  line s!"    (h : {validate} principal request = .ok evidence) : {pred} principal request :="
  line "  Protovalidate.Decision.pred_of_toExcept_ok h\n"
  line ("theorem " ++ validate ++ "_complete {principal request} (h : " ++ pred ++ " principal request) :")
  line s!"    ({validate} principal request).isOk := Protovalidate.Decision.toExcept_isOk h\n"
  line s!"structure {name}Call where\n  private mk ::\n  principal : {principal}\n  request : {input}"
  line s!"  policy : {pred} principal request\n"

private def streamKind (client server : Bool) :=
  if client then if server then "BidirectionalStreamingStream" else "ClientStreamingStream"
  else if server then "ServerStreamingStream" else "Unary"

public def services (g : File) : Gen Unit := do
  if !g.cfg.grpc then return
  for svc in g.desc.service do
    let service := svc.name.getD ""
    let parent := qualify g.pkg service
    let methods := g.plans.methods.filter (·.name.startsWith (parent ++ "."))
    if !methods.any (·.policy.isSome) then continue
    let s := ident service
    let mut handlers := #[]
    let mut paths := #[]
    let mut entries := #[]
    for m in methods do
      let n := m.desc.name.getD ""
      let method := s ++ "." ++ n
      let path := root parent ++ "." ++ ident (n ++ "Method")
      let handler := ident ("handle" ++ n)
      let client := m.desc.client_streaming.getD false
      let kind := streamKind client (m.desc.server_streaming.getD false)
      let output := root (fullName (m.desc.output_type.getD ""))
      let base := root m.input
      let refined := g.plans.validated.contains m.input
      let input := if refined then g.valid m.input else base
      let arg := if m.policy.isSome then method ++ "Call" else input
      handlers := handlers.push s!"  {handler} : Grpc.Typed{kind}Handler {arg} {output}"
      paths := paths.push path
      let auth := if m.policy.isSome then "Authenticated" else ""
      let key := if m.policy.isSome then " authenticator" else ""
      entries := entries.push s!"    |>.register{auth}{kind}Codec {path}{key} {base}.decode {output}.encode"
      entries := entries.push (if m.policy.isSome then "      (fun authenticated request => do" else "      (fun request => do")
      if refined then
        let validate := s!"Protovalidate.Authz.validateRequest {input}.validate"
        entries := entries.push (if client then s!"        let request := request.mapM ({validate})"
          else s!"        let request ← {validate} request")
      if let some rules := m.policy then
        policy method input refined rules
        entries := entries.push "        let principal := authenticated.value"
        entries := entries.push s!"        let call ← Protovalidate.Authz.authorize ({method}CheckPolicy principal request)"
        entries := entries.push s!"          (fun evidence => {method}Call.mk principal request evidence)"
        entries := entries.push s!"        service.{handler} call)"
      else entries := entries.push s!"        service.{handler} request)"
    line s!"structure {s} where"
    line (lines handlers.toList)
    line s!"\ndef {s}.register (registry : Grpc.Registry)"
    line s!"    (authenticator : Grpc.RequestAuthenticator {principal})"
    line s!"    (service : {s}) : Except Grpc.DuplicateMethod Grpc.Registry := do"
    line s!"  let registry ← registry.ensureMethodsAvailable #{array paths.toList}"
    line "  pure <| registry"
    line (lines entries.toList)
    line

end Protovalidate.Codegen.Emit
