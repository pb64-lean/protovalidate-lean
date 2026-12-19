import ShippingLean.shipping
import ShippingValid.shipping
import Protovalidate.Runtime
import examples.shipping.OrderPresence

/-!
Runtime behavior of the generated refinement types: `validate` decides the
CEL rules on plain (decoded) messages, producing the refined structure whose
types carry the constraints, and `toBase` forgets them again.
-/

open shipping.v1

/-!
The generated theorems are usable downstream (across the module boundary):
soundness hands back the declarative `ValidPred` over the *input* base value,
completeness discharges `isOk`, and the predicate's conjuncts project out.
-/

example {b : Order} {v : Valid.Order} (h : Valid.Order.validate b = .ok v) :
    Valid.Order.ValidPred b :=
  Valid.Order.validate_sound h

example {b : Order} {v : Valid.Order} (h : Valid.Order.validate b = .ok v) :
    ∀ x ∈ b.items, Valid.Item.ValidPred x :=
  (Valid.Order.validate_sound h).items_elems

example {b : Order} (h : Valid.Order.ValidPred b) : (Valid.Order.validate b).isOk :=
  Valid.Order.validate_complete h

example {bytes : ByteArray} {v : Valid.Order} (h : Valid.Order.decodeValid bytes = .ok v) :
    ∃ b, Order.decode bytes = .ok b ∧ Valid.Order.validate b = .ok v :=
  Valid.Order.decodeValid_sound h

def expect (cond : Bool) (msg : String) : IO Unit := do
  if cond then pure () else throw (IO.userError msg)

def expectOk (result : Except Protovalidate.Violation α) (msg : String) : IO α := do
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"{msg}: unexpected violation {e}")

def expectViolation (result : Except Protovalidate.Violation α) (ruleId : String) (msg : String) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"{msg}: expected violation {ruleId}, got ok")
  | .error e => expect (e.ruleId == ruleId) s!"{msg}: expected {ruleId}, got {e}"

def goodItem : Item := { sku := "widget", quantity := 2 }

def goodOrder : Order :=
  { id := "ord-1234"
    status := "NEW"
    items := #[goodItem]
    discount_cents := some 500 }

def main : IO Unit := do
  -- Batch checks have only the generated accessors, without descriptors.
  let wire := Std.HashMap.ofList [(99, #[Protobuf.Encoding.ProtoVal.VARINT 42])]
  let received := { goodOrder with
    labels := .ofList [("fragile", "yes")]
    items := #[{ goodItem with «Unknown.Fields» := wire }]
    «Unknown.Fields» := wire }
  expect (decide (OrderPresence.storedMaps received)) "unknown fields on order and item"
  for payer in [none, some (Order.payer_Type.customer_id ""), some (.customer_id "cust-1"),
                some (.account_id "cust-1")] do
    let order := { goodOrder with payer }
    let customer := payer.bind fun | .customer_id s => some s | _ => none
    expect (decide (OrderPresence.hinted order) == customer.isSome) "hinted arm"
    expect (decide (OrderPresence.active order) == customer.isSome) "dynamic arm"
    expect (decide (OrderPresence.wrapped (some order)) == customer.isSome) "wrapped arm"
    expect (decide (OrderPresence.customer order) == (customer == some "cust-1")) "arm value"
    expect (decide (OrderPresence.emptyCustomer order) == (customer.getD "").isEmpty) "arm default"
    expect (decide (OrderPresence.account order) == payer.any (· matches .account_id _)) "other arm"
  expect (!decide (OrderPresence.wrapped none)) "absent order"

  -- The getter defaults an absent string to "", while has observes storage.
  for tracking in [none, some "", some "TRK"] do
    let order := { goodOrder with tracking }
    let empty := (tracking.getD "").isEmpty
    expect (!decide (OrderPresence.hintedTrackingNull order)) "hinted tracking null"
    expect (!decide (OrderPresence.trackingNull order)) "tracking null"
    expect (decide (OrderPresence.hintedTrackingValue order)) "hinted tracking value"
    expect (decide (OrderPresence.trackingValue order)) "tracking value"
    expect (decide (OrderPresence.hintedTrackingEmpty order) == empty) "hinted tracking default"
    expect (decide (OrderPresence.trackingEmpty order) == empty) "tracking default"
    expect (decide (OrderPresence.hintedTrackingPresent order) == tracking.isSome) "hinted tracking presence"
    expect (decide (OrderPresence.trackingPresent order) == tracking.isSome) "tracking presence"
    expect (!decide (OrderPresence.trackingListNull order)) "tracking in list"
    expect (decide (OrderPresence.trackingMapValue order)) "tracking in map"
    expect (decide (OrderPresence.trackingKey order)) "tracking key"
    expect (decide (OrderPresence.trackingIndexedKey order)) "indexed tracking key"
    expect (decide (OrderPresence.trackingConcatKey order)) "tracking concatenation key"
    expect (decide (OrderPresence.trackingConcatDefault order) == empty) "tracking concatenation default"
    expect (!decide (OrderPresence.trackingConcatNegated order)) "negated tracking key"
    expect (decide (OrderPresence.trackingConcatAbsorbed order)) "guarded tracking concatenation"
    expect (decide (OrderPresence.trackingPrefix order) == (tracking.getD "").startsWith "T") "tracking prefix"

  -- Field rules on a nested message.
  let vItem ← expectOk (Valid.Item.validate goodItem) "good item"
  expect (vItem.sku.val == "widget") "item sku roundtrip"
  expectViolation (Valid.Item.validate { goodItem with sku := "ab" }) "sku.format" "short sku"
  expectViolation (Valid.Item.validate { goodItem with sku := "wiDget" }) "sku.format" "uppercase sku"
  expectViolation (Valid.Item.validate { goodItem with quantity := 0 }) "quantity.positive" "zero quantity"

  -- Field rules, multi-rule fields, Option fields, repeated message fields.
  let v ← expectOk (Valid.Order.validate goodOrder) "good order"
  expect (v.id.val == "ord-1234") "order id"
  expect (v.items.val.size == 1) "validated items count"
  expect (v.toBase.id == goodOrder.id) "toBase id"
  expect ((v.toBase.items.map (·.sku)) == #["widget"]) "toBase items"

  expectViolation (Valid.Order.validate { goodOrder with id := "ord-12345" }) "id.len" "long id"
  expectViolation (Valid.Order.validate { goodOrder with id := "xrd-1234" }) "id.prefix" "bad prefix"
  expectViolation (Valid.Order.validate { goodOrder with items := #[] }) "items.nonempty" "no items"
  expectViolation (Valid.Order.validate { goodOrder with items := #[{ goodItem with sku := "x" }] })
    "sku.format" "invalid nested item"
  expectViolation (Valid.Order.validate { goodOrder with discount_cents := some 150 })
    "discount.range" "odd discount"
  let noDiscount ← expectOk (Valid.Order.validate { goodOrder with discount_cents := none }) "absent optional"
  expect noDiscount.discount_cents.isNone "absent optional stays none"

  -- Message-level rule: SHIPPED requires tracking (CEL ternary as implication).
  expectViolation (Valid.Order.validate { goodOrder with status := "SHIPPED" })
    "order.tracking" "shipped without tracking"
  expectViolation (Valid.Order.validate { goodOrder with status := "SHIPPED", tracking := some "" })
    "order.tracking" "shipped with empty tracking"
  let shipped ← expectOk
    (Valid.Order.validate { goodOrder with status := "SHIPPED", tracking := some "TN123" })
    "shipped with tracking"
  expect shipped.tracking.isSome "tracking kept"

  -- Arithmetic with CEL overflow semantics: quantity * 100 computed in the
  -- CEL domain — an in-range violation and a 32-bit overflow both fail.
  expectViolation (Valid.Item.validate { goodItem with quantity := 10001 })
    "quantity.capacity" "over capacity"
  expectViolation (Valid.Item.validate { goodItem with quantity := 30000000 })
    "quantity.capacity" "capacity overflow guard"

  -- Map selection sugar: this.labels.priority is guarded key access.
  expectViolation
    (Valid.Order.validate { goodOrder with labels := Std.HashMap.ofList [("priority", "mid")] })
    "order.priority_label" "bad priority label"
  let prio ← expectOk
    (Valid.Order.validate { goodOrder with labels := Std.HashMap.ofList [("priority", "high")] })
    "good priority label"
  expect (prio.labels.contains "priority") "labels kept"
  discard <| expectOk (Valid.Order.validate { goodOrder with labels := Std.HashMap.ofList [("env", "prod")] })
    "absent priority key skips the rule"

  -- Indexing in a message rule: this.items[0] under an isSome guard.
  expectViolation
    (Valid.Order.validate { goodOrder with items := #[{ goodItem with quantity := 1001 }] })
    "order.first_item_qty" "first item too large"
  discard <| expectOk
    (Valid.Order.validate { goodOrder with items := #[{ goodItem with quantity := 999 }, goodItem] })
    "first item in range"

  IO.println "all shipping_valid assertions passed"
