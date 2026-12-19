import Test.SchemaFingerprint
import Lean
import ShippingValid.inventory
import ShippingValid.shipping
import ShippingValid.projections
import AuthzExampleValid.service
import DeliveryValid.delivery
import DeliveryValid.pickup
import ItineraryValid.itinerary
import RouteValid.route
import MoneyValid.money
import LocationValid.location
import WaypointValid.waypoint
import Pb64AuthzValid.principal
import SupportedCasesValid.bool
import SupportedCasesValid.«filename-with-dash»

/- After the transparent enum cutover all 1,502 public types were checked
for definitional equality against the Go generator. Pin the Lean expression
hashes as well, to detect changes to projections, constructors and proofs. -/
open Lean

-- Unwrap an absent imported message with the same transparent structure
-- literal as the CEL projection. Reducing the imported field must work.
example : ((none : Option common.v1.Location).getD {}).city = none := rfl

example : common.v1.Kind.«Default.Value».toInt32 = 0 := rfl
example : common.v1.Kind.fromInt32 0 = .builder_ := rfl
example : (common.v1.Kind.fromInt32 7).isKnown = false := rfl

-- Keep occurrences, including identical failures on map keys and values.
private def violations (name : Name) (e : Expr) (out : Array UInt64) : Array UInt64 :=
  match e with
  | .app (.app (.app (.const ``Protovalidate.Violation.mk _) (.lit (.strVal path)))
      (.lit (.strVal rule))) (.lit (.strVal msg)) => out.push (hash (name,path,rule,msg))
  | .app f x => violations name x (violations name f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => violations name b out
  | .letE _ _ v b _ => violations name b (violations name v out)
  | _ => out

run_cmd do
  let env ← getEnv
  let mut labels := #[]
  for (m,data) in env.header.moduleNames.zip env.header.moduleData do
    if !m.getRoot.toString.endsWith "Valid" then continue
    for n in data.constNames do
      if !(n.toString.endsWith ".checkPred" || n.toString.endsWith "CheckPolicy") then continue
      if let some (.defnInfo d) := env.find? n then
        labels := violations n d.value labels
  let digest := hash (labels.qsort (· < ·))
  unless labels.size == 179 && digest == 16487755213153162151 do
    throwError m!"diagnostic drift ({labels.size} labels, hash {digest})"

private def publicAPI (env : Environment) (info : ConstantInfo) : Bool :=
  let n := info.name
  if n.isInternal || isPrivateName n then false else
  match info with
  | .ctorInfo _ | .inductInfo _ => true
  | _ =>
    let s := n.getString!
    env.isProjectionFn n || #["toBase","validate","ofPred","checkPred","decodeValid",
      "ValidPred","validate_sound","validate_complete","decodeValid_sound","schema_preserves",
      "schema_native_preserves","validate_source_sound","validate_source_complete",
      "schema_observe_ofPred","schema_required_presence","schemaRules","schemaValue",
      "schemaDefaultField","register","registerAuthorized"].any (· == s) ||
      (s.splitOn "ValidatePolicy").length > 1 || s.endsWith "_or_default"

run_cmd do
  let baseline : Array (String × Nat × UInt64) := #[
    ("AuthzExampleValid.service", 172, 7745320318770686804),
    ("DeliveryValid.delivery", 31, 8984169692443301482),
    ("DeliveryValid.pickup", 6, 10448273608973701811),
    ("ItineraryValid.itinerary", 67, 8035744045438241948),
    ("LocationValid.location", 6, 9129037461963040085),
    ("MoneyValid.money", 28, 4576044148395762068),
    ("Pb64AuthzValid.principal", 28, 10601956710666462375),
    ("RouteValid.route", 28, 13786073364475741612),
    ("ShippingValid.inventory", 510, 8362139572654121812),
    ("ShippingValid.projections", 473, 13806419320659078616),
    ("ShippingValid.shipping", 110, 4597786788614780320),
    ("WaypointValid.waypoint", 43, 3256466721134010749)]
  let env ← getEnv
  for (m,count,digest) in baseline do
    let some i := env.header.moduleNames.findIdx? (·.toString == m)
      | throwError "missing generated module {m}"
    let mut api := #[]
    for n in env.header.moduleData[i]!.constNames do
      let some info := env.find? n | continue
      if publicAPI env info then api := api.push (n.toString, hash info.type)
    let actual := hash (api.qsort (·.1 < ·.1))
    unless count == api.size && digest == actual do
      logError m!"declarations changed in {m} ({api.size} names and types, hash {actual})"
  -- Compare the emitted definitions too, including skipped edges and CEL syntax.
  let path := (← IO.getEnv "PV_SCHEMAS").getD "Test/Parity/schemas.tsv"
  let rows := (← IO.FS.lines path).filter (!·.isEmpty)
  let mut actual := #[]
  for (name,_,_) in baseline do
    let some i := env.header.moduleNames.findIdx? (·.toString == name) | unreachable!
    for n in env.header.moduleData[i]!.constNames do
      if n.isInternal || isPrivateName n || !n.toString.endsWith ".schemaRules" then continue
      let name := (n.getPrefix.toString (escape := false)).replace ".Valid." "."
      let ref := mkIdent n
      actual := actual.push (← `(($(Lean.quote name), $ref)))
  let expected : Array (TSyntax `term) := rows.map Lean.quote
  Elab.Command.elabCommand (← `(run_cmd do
    let entries : Array (String × Protovalidate.Schema.MessageRules) := #[$actual,*]
    let digests := entries.map fun (name, rules) => name ++ "\t" ++ toString (hash (schemaText rules))
    let want : Array String := #[$expected,*]
    unless want.size == 55 && want == digests.qsort (· < ·) do
      throwError m!"emitted schema mismatch {digests.filter (!want.contains ·)}"))
