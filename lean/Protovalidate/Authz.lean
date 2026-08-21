module

public import Grpc
public import Protovalidate.Runtime

public section

namespace Protovalidate.Authz

/-- A Type-valued carrier for a policy proof. Lean's `Except` and `IO` return
Types rather than bare Props; generated validation uses this wrapper while
the final private Call stores the proposition itself. -/
structure Evidence (policy : Prop) : Type where
  proof : policy

/-- Validate decoded request content. Request/message rule failures are client
input errors, independently of whether the method also has an authorization
policy. -/
def validateRequest (validate : α → Except Violation β) (input : α) :
    Grpc.GrpcM β :=
  match validate input with
  | .ok value => pure value
  | .error violation =>
      throw (Grpc.Status.invalidArgument (toString violation))

/-- Turn a generated evidence-carrying method-policy decision into an RPC
capability through a proof-consuming constructor. Authentication has already
succeeded at END_HEADERS; a false policy therefore means PERMISSION_DENIED,
not UNAUTHENTICATED. -/
def authorize {policy : Prop} (decision : Decision policy)
    (accept : policy → α) : Grpc.GrpcM α :=
  match decision with
  | .ok proof => pure (accept proof)
  | .fail _ violation =>
      throw (Grpc.Status.error .permissionDenied (toString violation))

end Protovalidate.Authz
