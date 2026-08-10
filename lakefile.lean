import Lake
open Lake DSL

/-!
# lakefile.lean — IDE project model only.

Bazel owns the authoritative build and generated-code pipeline. This package
lets `lake serve` and editors resolve the hand-written Protovalidate runtime
and its protobuf dependency from the sibling checkout.
-/

package «protovalidate-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «rules-lean-grpc» from "../grpc-lean"

lean_lib «Protovalidate» where
  srcDir := "lean"
  roots := #[
    `Protovalidate.Cel,
    `Protovalidate.Runtime,
  ]
