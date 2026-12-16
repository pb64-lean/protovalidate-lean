import ShippingLean.inventory
import ShippingLean.shipping
import ShippingValid.inventory
import ShippingValid.shipping
import Protovalidate.Runtime

/-!
Runtime behavior of the standard-rule vocabulary: string/numeric/bytes/enum
rules, ignore-zero escapes, required (both the Option-unwrapping and the
non-zero forms), quantified repeated/map rules, decodeValid, and cross-file
validated references (shipping.Order embeds catalog.Product).
-/

open catalog.v1

def goodProduct : Product :=
  { sku := "widget-9", region := "us", stock := 5, price_cents := 100,
    batch := 2, rating := 4.5, checksum := ByteArray.mk #[0x89, 0x50, 1, 2],
    tier := .PREMIUM, tags := #["home", "garden"],
    attrs := Std.HashMap.ofList [("color", "red")], owner := some "bill",
    published := true, contact := "" }

def expect (cond : Bool) (msg : String) : IO Unit := do
  if cond then pure () else throw (IO.userError msg)

def expectOk (result : Except Protovalidate.Violation α) (msg : String) : IO α := do
  match result with
  | .ok value => pure value
  | .error e => throw (IO.userError s!"{msg}: unexpected violation {e}")

def expectId (r : Except Protovalidate.Violation α) (id : String) (label : String) : IO Unit := do
  match r with
  | .error e => expect (!id.isEmpty && e.ruleId == id) s!"{label}: expected {id}, got {e}"
  | .ok _ => throw (IO.userError s!"{label}: expected {id}, got ok")

def main : IO Unit := do
  let table : SchemaTable := { rows := #[{}], labels := #["x"] }
  discard <| expectOk (Valid.SchemaTable.validate table) "absent inner defaults to zero"
  expectId (Valid.SchemaTable.validate { table with rows := #[{ inner := some { qty := 7 } }] })
    "table.zero" "present inner quantity"
  expectId (Valid.SchemaTable.validate { table with rows := #[] }) "table.zero" "missing row"
  expectId (Valid.SchemaTable.validate { table with labels := #["y"] }) "table.label" "first label"
  discard <| expectOk (Valid.SchemaEnumPresence.validate {}) "absent enum defaults"
  expectId (Valid.SchemaEnumPresence.validate { optional_tier := some (.«Unknown.Value» 1) })
    "enum.optional" "optional enum numeric value"
  expectId (Valid.SchemaEnumPresence.validate { selection := some (.selected_tier (.«Unknown.Value» 1)) })
    "enum.selected" "selected enum numeric value"
  discard <| expectOk (Valid.SchemaEnumPresence.validate { selection := some (.selected_tier .TIER_UNSPECIFIED) }) "present zero-valued enum"
  -- the valid product validates, unwraps required owner, and roundtrips
  let v ← match Valid.Product.validate goodProduct with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"good product: {e}")
  unless v.owner.val == "bill" do throw (IO.userError "owner unwrap")
  unless v.toBase.owner == some "bill" do throw (IO.userError "toBase rewrap")

  -- standard rules, one violation each
  expectId (Valid.Product.validate { goodProduct with sku := "X" }) "string.min_len" "min_len"
  expectId (Valid.Product.validate { goodProduct with sku := "Bad-CAPS" }) "string.pattern" "pattern"
  expectId (Valid.Product.validate { goodProduct with contact := "not-an-email" }) "string.email" "email"
  discard <| expectOk (Valid.Product.validate { goodProduct with contact := "" }) "email ignore-zero escape"
  expectId (Valid.Product.validate { goodProduct with region := "mars" }) "string.in" "in"
  expectId (Valid.Product.validate { goodProduct with stock := -1 }) "int32.gte_lt" "int range"
  -- descriptor-aware arithmetic: `this * 10000` is evaluated at CEL's 64-bit
  -- width, so an intermediate outside Int32 is not an overflow. stock = 300000
  -- makes the product 3e9 (> Int32.maxValue) and must still pass.
  discard <| expectOk (Valid.Product.validate { goodProduct with stock := 300000 }) "widened arithmetic in range"
  expectId (Valid.Product.validate { goodProduct with stock := 600000 }) "stock.reserved" "widened arithmetic out of range"
  expectId (Valid.Product.validate { goodProduct with price_cents := 0 }) "required" "required non-zero"
  expectId (Valid.Product.validate { goodProduct with rating := 9.0 }) "double.gte_lte" "float range"
  discard <| expectOk (Valid.Product.validate { goodProduct with published := false }) "bool ignore-zero escape"
  expectId (Valid.Product.validate { goodProduct with checksum := ByteArray.mk #[1, 2, 3, 4] }) "bytes.prefix" "bytes prefix"
  expectId (Valid.Product.validate { goodProduct with tier := .LEGACY }) "enum.not_in" "enum not_in"
  expectId (Valid.Product.validate { goodProduct with tier := .«Unknown.Value» 42 }) "enum.defined_only" "enum defined_only"
  discard <| expectOk (Valid.Product.validate { goodProduct with tier := .«Unknown.Value» 1 }) "enum rules observe numeric value"
  expectId (Valid.Product.validate { goodProduct with tier := .TIER_UNSPECIFIED }) "tier.assigned" "enum custom cel (as int)"
  expectId (Valid.Product.validate { goodProduct with tags := #[] }) "repeated.min_items" "min_items"
  expectId (Valid.Product.validate { goodProduct with tags := #["a"] }) "repeated.items" "items"
  expectId (Valid.Product.validate { goodProduct with tags := #["home", "home"] }) "repeated.unique" "unique"
  expectId (Valid.Product.validate { goodProduct with attrs := Std.HashMap.ofList [("BAD", "x")] }) "map.keys" "map keys"
  expectId (Valid.Product.validate { goodProduct with attrs := Std.HashMap.ofList [("k", "")] }) "map.values" "map values"
  expectId (Valid.Product.validate { goodProduct with owner := none }) "required" "required option"
  expectId (Valid.Product.validate { goodProduct with owner := some "x" }) "string.min_len" "owner min_len"
  expectId (Valid.Product.validate { goodProduct with homepage := some "not a uri" }) "string.uri" "uri"

  -- Comprehension binders carry the element's descriptor type: the product is
  -- computed at CEL's 64-bit width (300000 * 10000 = 3e9 leaves Int32 and is
  -- still fine), and enum elements compare through their .toInt32 view.
  discard <| expectOk (Valid.Product.validate { goodProduct with lot_sizes := #[1, 300000] }) "binder widened arithmetic"
  expectId (Valid.Product.validate { goodProduct with lot_sizes := #[1, 600000] }) "lots.capacity" "binder arithmetic out of range"
  discard <| expectOk (Valid.Product.validate { goodProduct with tier_history := #[.BASIC, .PREMIUM] }) "enum elements as ints"
  expectId (Valid.Product.validate { goodProduct with tier_history := #[.«Unknown.Value» 42] })
    "tiers.known" "enum element above bound"
  expectId (Valid.Product.validate { goodProduct with tier_history := #[.BASIC, .«Unknown.Value» (-1)] })
    "tiers.known" "negative enum after the first tier"
  -- An enum reached through indexing gets the same integer view, under the
  -- guard that makes an out-of-range index false (CEL's error). The empty
  -- array takes the size() disjunct, so the guard is never forced.
  discard <| expectOk (Valid.Product.validate { goodProduct with tier_history := #[.LEGACY, .TIER_UNSPECIFIED] }) "indexed enum element"
  expectId (Valid.Product.validate { goodProduct with tier_history := #[.TIER_UNSPECIFIED, .BASIC] })
    "product.first_tier" "indexed enum element below bound"
  discard <| expectOk (Valid.Product.validate { goodProduct with tier_history := #[] }) "empty array: index guard unforced"

  -- A `float` field is compared at CEL's double precision. The Float32
  -- nearest 1.1 is 1.10000002384…, which is *greater* than the double 1.1, so
  -- CEL rejects it — and so must the refinement. Comparing in Float32 (where
  -- the literal would round to that same value) would have accepted it.
  discard <| expectOk (Valid.Product.validate { goodProduct with weight_kg := 1.0 }) "float under cap"
  expectId (Valid.Product.validate { goodProduct with weight_kg := 1.1 }) "weight.cap" "float double-precision cap"
  expectId (Valid.Product.validate { goodProduct with weight_kg := -1.0 }) "float.gte" "float gte"

  -- encode → decodeValid roundtrip
  let base := v.toBase
  match base.encode with
  | .error e => throw (IO.userError s!"encode: {e}")
  | .ok bs =>
    match Valid.Product.decodeValid bs with
    | .ok v2 => unless v2.sku.val == "widget-9" do throw (IO.userError "decodeValid roundtrip")
    | .error e => throw (IO.userError s!"decodeValid: {e}")

  -- cross-file validated reference: Order embeds Valid.Product
  let order : shipping.v1.Order :=
    { id := "ord-1234", status := "NEW",
      items := #[{ sku := "widget", quantity := 2 }],
      featured := some goodProduct }
  match shipping.v1.Valid.Order.validate order with
  | .ok vo =>
    match vo.featured with
    | some fp => unless fp.sku.val == "widget-9" do throw (IO.userError "featured sku")
    | none => throw (IO.userError "featured missing")
  | .error e => throw (IO.userError s!"order with featured: {e}")
  expectId (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with sku := "X" } })
    "string.min_len" "violation surfaces through cross-file embed"

  -- cross-TARGET validated reference: Order embeds common.v1.Valid.Money
  let priced := { order with total := some ({ currency := "USD", amount_cents := 995 } : common.v1.Money) }
  match shipping.v1.Valid.Order.validate priced with
  | .ok vo =>
    match vo.total with
    | some m => unless m.currency.val == "USD" do throw (IO.userError "money currency")
    | none => throw (IO.userError "total missing")
  | .error e => throw (IO.userError s!"order with total: {e}")
  expectId (shipping.v1.Valid.Order.validate
    { order with total := some { currency := "US", amount_cents := 1 } })
    "string.len" "violation surfaces through cross-target embed"
  expectId (shipping.v1.Valid.Order.validate
    { order with total := some { currency := "USD", amount_cents := -1 } })
    "int64.gte" "money amount"

  -- validated oneof sums: required, member rules, nested validated payloads
  expectId (Valid.Payment.validate {}) "required" "oneof required"
  expectId (Valid.Payment.validate { method := some (.iban "short") }) "string.min_len" "oneof member rule"
  expectId (Valid.Payment.validate { method := some (.store_credit_product { goodProduct with sku := "Bad-CAPS" }) })
    "string.pattern" "oneof nested payload rule"
  let pay ← expectOk (Valid.Payment.validate { method := some (.iban "DE89370400440532013000") }) "good payment"
  match pay.method with
  | .iban i => expect (i.val.startsWith "DE") "iban payload"
  | _ => throw (IO.userError "wrong oneof case")
  match pay.toBase.method with
  | some (.iban s) => expect (s == "DE89370400440532013000") "oneof toBase roundtrip"
  | _ => throw (IO.userError "oneof toBase case")
  discard <| expectOk (Valid.Payment.validate { method := some (.cash_note "iou") }) "unconstrained member"

  -- member value access in message rules (CEL value-or-default semantics)
  expectId (Valid.Payment.validate { method := some (.iban "GB82WEST12345698765432") })
    "payment.iban_country" "member value access (required oneof)"
  expectId (Valid.Payment.validate
    { method := some (.cash_note "x"), receipt := some (.email_to "not-an-email") })
    "payment.receipt_email" "member value access (base sum accessor)"
  discard <| expectOk (Valid.Payment.validate
    { method := some (.cash_note "x"), receipt := some (.email_to "a@example.com") }) "receipt email ok"
  discard <| expectOk (Valid.Payment.validate
    { method := some (.cash_note "x"), receipt := some (.sms_to "+123") }) "sms receipt skips email rule"
  expectId (shipping.v1.Valid.Order.validate
    { order with payer := some (.customer_id "abcdefghijklmnopqrstu") })
    "order.payer_len" "member value access (optional constrained oneof)"

  -- member rules on a non-required oneof (Order.payer)
  expectId (shipping.v1.Valid.Order.validate { order with payer := some (.customer_id "ab") })
    "string.min_len" "payer member rule"
  let paid ← expectOk (shipping.v1.Valid.Order.validate { order with payer := some (.customer_id "abc") }) "payer ok"
  expect (paid.toBase.payer.isSome) "payer toBase"

  -- message rules traversing nested validated / optional fields (CEL
  -- value-or-default semantics: unset reads as the default instance)
  expectId (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with sku := "banned" } })
    "order.featured_not_banned" "nested valid value access"
  expectId (shipping.v1.Valid.Order.validate
    { order with total := some { currency := "USD", amount_cents := 2000000 } })
    "order.total_cap" "cross-target nested value access"
  expectId (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with dims := some { weight_grams := 60000 } } })
    "order.featured_weight" "deep traversal (two message hops)"
  discard <| expectOk (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with dims := some { weight_grams := 100 } } }) "deep traversal in range"
  expectId (shipping.v1.Valid.Order.validate { order with tracking := some "TN" })
    "order.tracking_len" "optional scalar value access"
  discard <| expectOk (shipping.v1.Valid.Order.validate { order with tracking := some "TN123" }) "tracking long enough"
  expectId (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with tier := .BASIC } })
    "order.featured_tier" "enum leaf in message rule"

  -- nested oneof member access in message rules (final and intermediate hops)
  expectId (shipping.v1.Valid.Order.validate
    { order with payment := some { method := some (.cash_note "iou-void") } })
    "order.payment_note" "nested member final select"
  expectId (shipping.v1.Valid.Order.validate
    { order with payment := some { method := some (.store_credit_product { goodProduct with sku := "banned" }) } })
    "order.payment_credit_sku" "nested member intermediate hop"
  discard <| expectOk (shipping.v1.Valid.Order.validate
    { order with payment := some { method := some (.iban "DE89370400440532013000") } }) "payment defaults pass member rules"

  -- has() on nested members and nested implicit-presence fields
  expectId (shipping.v1.Valid.Order.validate
    { order with payment := some { method := some (.cash_note "ab") } })
    "order.payment_note_len" "nested member has() guard"
  discard <| expectOk (shipping.v1.Valid.Order.validate
    { order with payment := some { method := some (.cash_note "credit") } }) "nested member has() satisfied"
  expectId (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with contact := "a@b.co" } })
    "order.featured_contact_domain" "nested implicit-scalar has() guard"
  discard <| expectOk (shipping.v1.Valid.Order.validate
    { order with featured := some { goodProduct with contact := "x@example.com" } }) "nested implicit-scalar has() satisfied"

  -- well-known-type field with timestamp rules (gte 2000-01-01)
  discard <| expectOk (shipping.v1.Valid.Order.validate
    { order with created_at := some (Cel.Timestamp.mk 1893456000 0) }) "created_at in range"
  expectId (shipping.v1.Valid.Order.validate
    { order with created_at := some (Cel.Timestamp.mk 0 0) })
    "timestamp.gte" "created_at before 2000"
  discard <| expectOk (shipping.v1.Valid.Order.validate order) "created_at absent"

  discard <| expectOk (Valid.SchemaSingleton.validate { value := 7 }) "inclusive singleton"
  for value in [6, 8] do
    expectId (Valid.SchemaSingleton.validate { value }) "int64.gte_lte" "outside inclusive singleton"

  discard <| expectOk (Valid.SchemaFlags.validate { enabled := true, ready := true }) "Boolean predicates"
  expectId (Valid.SchemaFlags.validate { ready := true }) "this.enabled" "bare Boolean field"
  expectId (Valid.SchemaFlags.validate { enabled := true, disabled := true, ready := true })
    "!this.disabled" "negated Boolean field"
  expectId (Valid.SchemaFlags.validate { enabled := true }) "this" "field-level Boolean shorthand"

  let composition : catalog.v1.SchemaComposition := {}
  let badChild : catalog.v1.SchemaChild := { positive := 0 }
  let goodChild : catalog.v1.SchemaChild := { positive := 1 }
  discard <| expectOk (catalog.v1.Valid.SchemaComposition.validate composition) "schema absent fields"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with optional_positive := some 0 })
    "int64.gt" "explicit presence does not ignore a present zero"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with child := some badChild })
    "message" "local field CEL retains nested validation"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with children := ({} : Std.HashMap String catalog.v1.SchemaChild).insert "bad" badChild })
    "map.values.message" "map message values are recursively validated"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with selection := some (.selected_child badChild) })
    "message" "oneof local CEL retains nested validation"
  discard <| expectOk (catalog.v1.Valid.SchemaComposition.validate
    { composition with
      ignored_child := some badChild
      ignored_children := #[badChild]
      ignored_map := ({} : Std.HashMap String catalog.v1.SchemaChild).insert "bad" badChild }) "IGNORE_ALWAYS suppresses all recursive validation"
  discard <| expectOk (catalog.v1.Valid.SchemaComposition.validate
    { composition with
      child := some goodChild
      children := ({} : Std.HashMap String catalog.v1.SchemaChild).insert "good" goodChild
      selection := some (.selected_child goodChild)
      precise_interval := 9007199254740992 }) "composed nested validation accepts valid children"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with precise_interval := 1 })
    "int64.gte_lte" "large adjacent integer bounds reject outside values"
  discard <| expectOk (catalog.v1.Valid.SchemaComposition.validate
    { composition with zero_items := #[0, 1], zero_values := ({} : Std.HashMap String Int64).insert "zero" 0 }) "zero-valued items are ignored and item required is redundant"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with zero_items := #[0, -1] })
    "repeated.items" "nonzero items still obey their constraints"
  expectId (catalog.v1.Valid.SchemaComposition.validate
    { composition with enum_values := ({} : Std.HashMap String catalog.v1.Tier).insert "tier" .LEGACY })
    "map.values" "map enum value rules use the value descriptor"
  discard <| expectOk (catalog.v1.Valid.SchemaComposition.validate
    { composition with
      ignored_item_rules := #[badChild]
      ignored_value_rules := ({} : Std.HashMap String catalog.v1.SchemaChild).insert "bad" badChild }) "item IGNORE_ALWAYS suppresses recursive validation"
  expectId (catalog.v1.Valid.SchemaMessageOneof.validate {})
    "message.oneof" "required message oneof rejects no fields"
  expectId (catalog.v1.Valid.SchemaMessageOneof.validate { text := "abc", numbers := #[1, 2] })
    "message.oneof" "message oneof rejects multiple fields"
  discard <| expectOk (catalog.v1.Valid.SchemaMessageOneof.validate { text := "abc" }) "message oneof implicitly ignores unset container constraints"
  discard <| expectOk (catalog.v1.Valid.SchemaMessageOneof.validate { numbers := #[1, 2] }) "message oneof implicitly ignores unset scalar constraints"
  expectId (catalog.v1.Valid.SchemaRequiredZero.validate {})
    "required" "required precedes ignore-zero"

  let floatZeros : catalog.v1.SchemaFloatZero := {
    required_double := 1
    required_float := 1
    positive := #[Float.ofBits 0, Float.ofBits 0x8000000000000000, 1]
    positive_float := #[Float32.ofBits 0, Float32.ofBits 0x80000000, 1]
  }
  discard <| expectOk (catalog.v1.Valid.SchemaFloatZero.validate floatZeros) "both IEEE zeros are ignored in scalar items"
  expectId (catalog.v1.Valid.SchemaFloatZero.validate
    { floatZeros with required_double := Float.ofBits 0x8000000000000000 })
    "required" "negative double zero does not satisfy required"
  expectId (catalog.v1.Valid.SchemaFloatZero.validate
    { floatZeros with required_float := Float32.ofBits 0x80000000 })
    "required" "negative float zero does not satisfy required"
  expectId (catalog.v1.Valid.SchemaFloatZero.validate { floatZeros with positive := #[-1] })
    "repeated.items" "nonzero double items retain their rules"

  IO.println "all inventory_valid assertions passed"
