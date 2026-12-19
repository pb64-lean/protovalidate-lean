import Pb64Authz.annotations
import Pb64AuthzValid.principal

open pb64.authz.v1

example (p : Valid.Principal) : p.id.val > 0 := p.id.property

def main : IO Unit := do
  let principal : Principal := { id := 7, roles := #["reader"] }
  let .ok bytes := principal.encode | throw (IO.userError "principal encode failed")
  let .ok p := Valid.Principal.decodeValid bytes | throw (IO.userError "principal rejected")
  unless p.id.val == principal.id && p.roles.val == principal.roles do
    throw (IO.userError "principal changed")
  let .error v := Valid.Principal.validate { principal with roles := #["reader", "reader"] }
    | throw (IO.userError "duplicate role accepted")
  unless v.ruleId == "repeated.unique" do throw (IO.userError s!"unexpected violation {v}")
