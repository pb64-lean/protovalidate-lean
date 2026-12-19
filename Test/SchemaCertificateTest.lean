import Lean
import Test.CompiledValidator

open Protovalidate Protovalidate.Schema Cel.Source Checkout

-- Freeze the full set of statements in addition to checking the principal
-- theorem types in the exact-mode policies.
run_cmd do
  let env ← Lean.getEnv
  let mut baseline := #[]
  let mut checked := #[]
  for i in [:198] do
    let name := s!"certificate{i}".toName
    let some (.thmInfo t) := env.find? name | throwError "missing {name}"
    let some (.thmInfo c) := env.find? (name.appendAfter "_checked") | throwError "missing {name}_checked"
    baseline := baseline.push (hash t.type)
    checked := checked.push (hash c.type)
  unless hash baseline == 17290228656043229265 && hash checked == 11551392136589051987 do
    throwError "source certificate types changed"

private def expect (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def main : IO Unit := do
  for (input, expected) in [
      (Request.mk 1 none, none), (⟨1,some "https://example.org/"⟩, none),
      (⟨0,some ""⟩, some "positive"), (⟨1,some ""⟩, some "string.uri_empty"),
      (⟨1,some "?"⟩, some "string.uri")] do
    let actual := match validate input with
      | .ok _ => none
      | .error v => some v.ruleId
    expect (actual == expected) s!"expected {expected}, got {actual}"
  let p := Primitives.ofCel native
  let bad := UInt64.ofNat 0x7ff8000000000001
  let finite := Standard.double {} true
  expect (finite.failureId p "double" bad == some "double.finite") "NaN is not finite"
  let bounded := Standard.double {lower := some ⟨bad,false⟩, upper := some ⟨0,true⟩} false
  expect (bounded.failureId p "double" (0 : UInt64) == some "double.gt_lte") "NaN range"
  let msg := Standard.string {characters := {minimum := some 2}, format := some .email}
  expect (msg.failureId p "string" "" == some "string.min_len") "order before empty format"
  let distinct := Standard.repeated {} true
  expect (distinct.failureId p "repeated" [.double 0,.double 0x8000000000000000] ==
    some "repeated.unique") "signed zeros must collide"
  expect (distinct.failureId p "repeated" [.double bad,.double bad] == none) "NaN is unequal"
  let required := { quantity with required := true, ignore := Ignore.ifZeroValue }
  expect (required.needsPresence && !required.runs (nonzero (.double 0x8000000000000000)))
    "required still checks an implicit negative zero"
  expect (site.runs true && !site.runs false && !ignored.needsPresence && !ignored.runs true)
    "invalid presence behavior"
