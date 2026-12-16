module

public import AuthzExampleValid.service
public meta import Pb64Authz.principal
public meta import Pb64AuthzValid.principal
public meta import AuthzExampleLean.service
public meta import AuthzExampleValid.service

public section

namespace AuthzExampleTest

open authz.example.v1

/-- The generated handler receives both server-authenticated identity and the
request, together with the method CEL proofs. No wire Principal exists. -/
def service : Valid.ExampleService := {
  handleCreate := fun call => do
    have _owner : call.principal.toBase.id = call.request.toBase.user_id :=
      call.policy.authz_create_self
    have _role :
        "editor" ∈ call.principal.toBase.roles ∨
        "admin" ∈ call.principal.toBase.roles := by
      simpa [Cel.containsBy, Cel.toList, Cel.CollectionList.toList,
        Array.any_eq_true', -Array.any_eq_true] using
        call.policy.authz_create_editor
    have _delegation := call.policy.authz_create_delegation
    have _note := call.policy.authz_create_note
    have _email := call.policy.authz_create_email
    have _environment := call.policy.authz_create_environment
    have _items := call.policy.authz_create_items
    pure { value := call.request.toBase.name }
  handleLookup := fun call =>
    pure { value := toString call.request.toBase.id }
  handleWatch := fun call =>
    Grpc.MessageStream.ofArray #[{ value := toString call.request.toBase.id }]
  handlePing := fun _ => pure { value := "pong" }
  handlePublicUpload := fun requests => do
    let requests ← requests.collect
    pure { value := toString requests.size }
}

def registryFor (principal : pb64.authz.v1.Valid.Principal) :
    Except Grpc.DuplicateMethod Grpc.Registry :=
  Valid.ExampleService.register Grpc.Registry.empty
    (.pure fun _ => .ok principal) service

#check Valid.ExampleService.CreateCall
#check Valid.ExampleService.CreatePolicy
#check Valid.ExampleService.CreateValidatePolicy_sound
#check Valid.ExampleService.CreateValidatePolicy_complete

/-- error: Unknown constant `authz.example.v1.Valid.ExampleService.CreateCall.mk` -/
#guard_msgs (error, substring := true) in
#check Valid.ExampleService.CreateCall.mk

/-- error: invalid {...} notation, constructor for `Valid.ExampleService.CreateCall` is marked as private -/
#guard_msgs (error, substring := true) in
def forgeCreateCall
    (principal : pb64.authz.v1.Valid.Principal)
    (request : Valid.CreateRequest)
    (policy : Valid.ExampleService.CreatePolicy principal request) :
    Valid.ExampleService.CreateCall :=
  { principal := principal, request := request, policy := policy }

/-- error: invalid {...} notation, constructor for `Valid.ExampleService.CreateCall` is marked as private -/
#guard_msgs (error, substring := true) in
def rewriteCreateCall (call : Valid.ExampleService.CreateCall) :
    Valid.ExampleService.CreateCall :=
  { call with request := call.request }

private def policyResult (principalId requestId : UInt64) (roles : Array String)
    (fields : CreateRequest := {}) :
    Option String := do
  let principal ← (pb64.authz.v1.Valid.Principal.validate {
    id := principalId, roles := roles }).toOption
  let request ← (Valid.CreateRequest.validate { fields with
    user_id := requestId, name := "widget" }).toOption
  pure <| match Valid.ExampleService.CreateCheckPolicy principal request with
    | .ok _ => "ok"
    | .fail _ violation => violation.ruleId

-- The first annotation wins, matching protovalidate's rule order.
#guard policyResult 8 7 #["editor"] == some "authz.create.self"
#guard policyResult 8 8 #["viewer"] == some "authz.create.editor"
#guard policyResult 8 8 #["editor"] == some "ok"
#guard policyResult 8 8 #["admin"] == some "ok"

-- Common Principal validation is independent of authorization policy: empty
-- role sets are valid, while duplicate or empty role names are not.
#guard (pb64.authz.v1.Valid.Principal.validate { id := 8, roles := #[] }).isOk
#guard !(pb64.authz.v1.Valid.Principal.validate {
  id := 8, roles := #["editor", "editor"] }).isOk
#guard !(pb64.authz.v1.Valid.Principal.validate {
  id := 8, roles := #[""] }).isOk

end AuthzExampleTest

private def expectValid (result : Except Protovalidate.Violation α) : IO α :=
  match result with
  | .ok value => pure value
  | .error violation => throw (IO.userError s!"unexpected violation: {violation}")

def main : IO Unit := do
  let create := fun fields => AuthzExampleTest.policyResult 8 8 #["editor"] fields
  let cases := [
    (AuthzExampleTest.policyResult 8 7 #["editor"], some "authz.create.self"),
    (AuthzExampleTest.policyResult 8 8 #["viewer"], some "authz.create.editor"),
    (AuthzExampleTest.policyResult 8 8 #["editor"], some "ok"),
    (AuthzExampleTest.policyResult 8 8 #["admin"], some "ok"),
    (create { delegation_id := some 7 }, some "authz.create.delegation"),
    (create { note := some (String.ofList (List.replicate 65 'a')) }, some "authz.create.note"),
    (create { contact := some (.email "user@other.example") }, some "authz.create.email"),
    (create { labels := Std.HashMap.ofList [("env", "staging")] }, some "authz.create.environment"),
    (create { items := #[{ quantity := 0 }] }, some "authz.create.items"),
    (create { items := #[{ quantity := 1, note := some "" }] }, some "authz.create.items"),
    (create { delegation_id := some 8, note := some (String.ofList (List.replicate 64 'a')),
              contact := some (.email "user@example.com"),
              labels := Std.HashMap.ofList [("env", "production")],
              items := #[{ quantity := 1 }] }, some "ok")]
  for (actual, expected) in cases do
    if actual != expected then
      throw (IO.userError s!"policy result {actual} did not equal {expected}")

  -- Generated registration uses these two runtime boundaries. Check their
  -- status mapping independently of transport dispatch.
  match ← (Protovalidate.Authz.validateRequest
      authz.example.v1.Valid.CreateRequest.validate
      ({ user_id := 0, name := "" } : authz.example.v1.CreateRequest)).run with
  | .error status =>
      if status.code ≠ .invalidArgument then
        throw (IO.userError s!"request failure mapped to {status.code}")
  | .ok _ => throw (IO.userError "invalid request unexpectedly validated")

  let viewer ← expectValid <| pb64.authz.v1.Valid.Principal.validate {
    id := 8, roles := #["viewer"] }
  let editor ← expectValid <| pb64.authz.v1.Valid.Principal.validate {
    id := 8, roles := #["editor"] }
  let request ← expectValid <| authz.example.v1.Valid.CreateRequest.validate {
    user_id := 8, name := "widget" }

  let select := fun (id itemId : UInt64) =>
    match authz.example.v1.Valid.SelectionService.SelectCheckPolicy editor
        { id, items := #[{ id := itemId }] } with
    | .ok _ => none
    | .fail _ violation => some violation.ruleId
  unless select 8 9 == some "select.match" do
    throw (IO.userError "exists_one compared the item with itself")
  unless select 0 0 == some "select.defined" do
    throw (IO.userError "list construction swallowed division by zero")
  unless (select 8 8).isNone && (select 1 1).isNone do
    throw (IO.userError "matching selection with a defined Boolean failed")

  -- Only the explicit null branch yields null. Reading an unset protobuf
  -- message field returns the default instance.
  let childCases : List (authz.example.v1.ChildRequest × Bool) := [
    ({ user_id := 0, child := none }, false),
    ({ user_id := 0, child := some {} }, false),
    ({ user_id := 1, child := none }, true),
    ({ user_id := 1, child := some {} }, true)]
  for (input, expected) in childCases do
    let nonNull := authz.example.v1.Valid.SelectionService.RequireChildValidatePolicy editor input
    let isNull := authz.example.v1.Valid.SelectionService.RequireNoChildValidatePolicy editor input
    unless nonNull.isOk == expected && isNull.isOk == !expected do
      throw (IO.userError s!"wrong null comparison for user {input.user_id}, child present {input.child.isSome}")

  -- Service registration preflights the complete method batch. Registering
  -- the same service twice must fail before any second entry can shadow the
  -- authenticated handlers under first-match registry lookup.
  let registry ← match AuthzExampleTest.registryFor editor with
    | .ok registry => pure registry
    | .error duplicate =>
        throw (IO.userError s!"initial registration collided at {duplicate.name.path}")
  match authz.example.v1.Valid.ExampleService.register registry
      (.pure fun _ => .ok editor) AuthzExampleTest.service with
  | .error duplicate =>
      if duplicate.name ≠ authz.example.v1.ExampleService.CreateMethod then
        throw (IO.userError s!"duplicate preflight reported {duplicate.name.path}")
  | .ok _ => throw (IO.userError "duplicate service registration unexpectedly succeeded")

  match ← (Protovalidate.Authz.authorize
      (authz.example.v1.Valid.ExampleService.CreateCheckPolicy viewer request)
      (fun _ => ())).run with
  | .error status =>
      if status.code ≠ .permissionDenied then
        throw (IO.userError s!"policy failure mapped to {status.code}")
  | .ok _ => throw (IO.userError "viewer unexpectedly passed editor policy")
  match ← (Protovalidate.Authz.authorize
      (authz.example.v1.Valid.ExampleService.CreateCheckPolicy editor request)
      (fun _ => ())).run with
  | .ok _ => pure ()
  | .error status => throw (IO.userError s!"editor policy failed: {status.code}")
  IO.println "authorized service policy assertions passed"
