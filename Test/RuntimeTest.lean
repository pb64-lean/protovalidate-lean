import Std
import Protovalidate.Cel
import Test.CelCorpus

/-!
Runtime semantics of the Cel shims: the regex engine, protovalidate's
string-format grammars, and timestamp/duration parsing and arithmetic.
Expectations mirror protovalidate's own library behavior.
-/

open Cel

def failures : IO.Ref (List String) → String → Bool → Bool → IO Unit :=
  fun ref label got want => do
    if got != want then ref.modify (label :: ·)

/-!
Guarded-translation shapes exactly as the generator emits them: propositions
over *runtime* values (function parameters), decided via the dependent-`ite`
`Decidable` instance. An out-of-range index, missing key, or overflowing
arithmetic must falsify the proposition — including under negation.
-/

def guardIdx (a : Array Int32) : Bool :=
  decide (if h : (a[0]?).isSome then (a[0]?).get h > 5 else False)

def guardIdxNeg (a : Array Int32) : Bool :=
  decide (if h : (a[0]?).isSome then ¬((a[0]?).get h > 5) else False)

def guardKey (m : Std.HashMap String String) : Bool :=
  decide (if h : (m["env"]?).isSome then (m["env"]?).get h = "prod" else False)

def guardKeyNe (m : Std.HashMap String String) : Bool :=
  decide (if h : (m["env"]?).isSome then (m["env"]?).get h ≠ "prod" else False)

def guardAdd (x : Int64) : Bool :=
  decide (if h : Cel.addOk x 1 then x + 1 > 0 else False)

def guardMul (x : Int64) : Bool :=
  decide (if h : Cel.mulOk x 2 then x * 2 = 42 else False)

open CelCorpus in
private def checkIterations (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- The operands fit in 32 bits. The sums require CEL's wider type.
  for expected in [true, false] do
    let i : Array Int32 := #[if expected then Int32.maxValue else -1]
    let u : Array UInt32 := #[if expected then 4294967295 else 0]
    let f : Array Float32 := #[if expected then 16777216 else 0]
    ck "signed step [*]" (decide (signed_step (i, false))) expected
    ck "signed step []" (decide (signed_step_iter (i, false))) expected
    ck "two iterator operands" (decide (signed_double (i, false))) expected
    ck "unsigned step [*]" (decide (unsigned_step (u, false))) expected
    ck "unsigned step []" (decide (unsigned_step_iter (u, false))) expected
    ck "unsigned filter and map" (decide (filter_then_map (u, false))) expected
    ck "float step [*]" (decide (float_step (f, false))) expected
    ck "float step []" (decide (float_step_iter (f, false))) expected
    let lines : Std.HashMap Int32 CelTest.Line := .ofList [(i[0]!, ⟨0, false⟩)]
    let counts : Std.HashMap UInt32 Int32 := .ofList [(u[0]!, 0)]
    ck "numeric key, message value" (decide (keys_number (lines, false))) expected
    ck "unsigned key step" (decide (keys_mixed_step (counts, false))) expected
    ck "read by original key" (decide (keys_mixed_lookup (counts, false))) expected
    let bytes := if expected then "xyz".toUTF8 else "abc".toUTF8
    let tier : CelTest.Tier := if expected then .BASIC else .PREMIUM
    ck "byte receiver" (decide (iter_bytes (#[bytes], false))) expected
    ck "enum iterator" (decide (iter_enum (#[tier], false))) expected
  -- Inferring 2^32 from the storage type would turn it into zero.
  ck "signed large [*]" (decide (signed_large (#[0], false))) false
  ck "signed large []" (decide (signed_large_iter (#[0], false))) false
  ck "unsigned large" (decide (unsigned_large (#[0], false))) false
  ck "filtered float precision" (decide (filter_rounded (#[Float32.ofBits 0x3dcccccd], false))) false
  let empty : CelTest.Cart := ⟨#[], {}, #[]⟩
  ck "no keys" (decide (keys_null empty)) true
  ck "zero-length key" (decide (keys_size {empty with by_name := .ofList [("", ⟨1, false⟩)]})) false
  ck "erased list" (decide (erased_list (1, false))) true
  ck "erased map" (decide (erased_map (1, false))) true
  ck "erased nested" (decide (erased_nested (1, false))) false
  ck "erased structure" (decide (erased_cart empty)) true
  ck "erased escaped" (decide (erased_escaped (1, false))) true

open CelCorpus in
private def checkSparse (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for ok in [true, false] do
    let keys : Std.HashMap UInt32 Int32 := .ofList [(if ok then 1 else 3, 7)]
    let negative : Std.HashMap Int32 UInt32 := .ofList [(if ok then -1 else 1, 7)]
    ck "key + key" (decide (key_sum (keys, false))) ok
    ck "reversed sum" (decide (key_sum_rev (keys, false))) ok
    ck "ordered sum" (decide (key_lt (keys, false))) ok
    ck "unsigned factor" (decide (key_mul (keys, false))) ok
    ck "signed sum" (decide (key_signed (negative, false))) ok
    ck "signed key" (decide (key_negative (negative, false))) ok
    ck "nested sum" (decide (key_nested (keys, false))) ok
    ck "map sums" (decide (key_sums (keys, false))) ok
    ck "lookup and sum" (decide (key_sum_lookup (keys, false))) ok
    ck "signed despite uint comparison" (decide (signed_neg (#[if ok then 0 else 1], false))) ok

    let n : Int32 := if ok then 7 else 0
    let signed : Std.HashMap Int32 Int32 := .ofList [(2, n)]
    let unsigned : Std.HashMap UInt32 Int32 := .ofList [(2, n), (0, n)]
    ck "double index" (decide (array_double (#[n], false))) ok
    ck "unsigned index" (decide (array_unsigned (#[0, n], false))) ok
    ck "computed signed index" (decide (lookup_computed (signed, false))) ok
    ck "computed unsigned index" (decide (lookup_unsigned (unsigned, false))) ok
    ck "double key" (decide (lookup_double (unsigned, false))) ok
    ck "masked lookup error" (decide (lookup_masked (signed, false))) ok
    ck "signed double key" (decide (lookup_signed64 (.ofList [(-1, n)], false))) ok
    let high : UInt64 := if ok then 9223372036854775808 else 9223372036854775809
    ck "exact double key" (decide (lookup_unsigned64 (.ofList [(high, 7)], false))) ok
    ck "string key" (decide (lookup_bound_string (.ofList [("k", n)], false))) ok
    ck "Boolean key" (decide (lookup_bound_bool (.ofList [(true, n)], false))) ok
    let bytes := if ok then "abc".toUTF8 else ByteArray.empty
    ck "byte value" (decide (lookup_bound_bytes (.ofList [(1, bytes)], false))) ok
    let tier := if ok then CelTest.Tier.BASIC else CelTest.Tier.PREMIUM
    ck "enum value" (decide (lookup_bound_enum (.ofList [(4294967295, tier)], false))) ok
    ck "element as index" (decide (lookup_bound_array (#[if ok then 0 else 1], false))) ok
    ck "float element as index" (decide (lookup_bound_float (#[if ok then 0 else 0.5], false))) ok

    let a : Array Int32 := #[if ok then 2 else 3]
    ck "append literal" (decide (concat_left (a, false))) ok
    ck "prepend literal" (decide (concat_right (a, false))) ok
    ck "append self" (decide (concat_both (a, false))) ok
    ck "append uint" (decide (concat_u (#[if ok then 2 else 3], false))) ok
    ck "append float" (decide (concat_float (#[if ok then 2 else 3], false))) ok
    ck "append nested" (decide (concat_nested (#[a], false))) ok
    ck "append empty" (decide (concat_empty (a, false))) ok
    ck "append to filtered keys" (decide (concat_keys (keys, false))) ok
    ck "append empty to keys" (decide (concat_empty_keys (keys, false))) ok
  ck "append wide literal" (decide (concat_large (#[2], false))) true
  ck "uint32 maximum key" (decide (key_max (.ofList [(4294967295, 0)], false))) true

  -- Put the would-be truncated key in the map. An error satisfies
  -- neither equality nor inequality, even if that key has a value.
  let m : Std.HashMap Int32 Int32 := .ofList [(-1294967296, 7)]
  let u : Std.HashMap UInt32 Int32 := .ofList [(0, 7), (4294967295, 7)]
  ck "fractional position" (decide (array_fraction (#[7], false))) false
  ck "fractional position ne" (decide (array_fraction_ne (#[7], false))) false
  ck "large position" (decide (array_over (#[7], false))) false
  ck "large position ne" (decide (array_over_ne (#[7], false))) false
  ck "signed key overflow" (decide (lookup_over (m, false))) false
  ck "signed key overflow ne" (decide (lookup_over_ne (m, false))) false
  ck "unsigned key overflow" (decide (lookup_unsigned_over (u, false))) false
  ck "negative unsigned key" (decide (lookup_negative (u, false))) false
  ck "fractional map key" (decide (lookup_fraction (u, false))) false

  let p := (((7 : Int64), false), false)
  ck "erased path" (decide (erase_path p)) true
  ck "erased map path" (decide (erase_path_map p)) true
  ck "erased nested path" (decide (erase_path_nested p)) false
  ck "empty transform path" (decide (erase_path_body p)) true
  ck "empty transform map path" (decide (erase_path_body_map p)) true
  ck "live path wins" (decide (erase_path_live p)) true
  ck "indirect erased path" (decide (erase_path_link p)) true
  ck "indirect map path" (decide (erase_path_link_map p)) true
  ck "indirect transform path" (decide (erase_path_link_body p)) true
  ck "product binder" (decide (binder_prod (7, false))) true
  ck "nested type binders" (decide (binder_ctor (7, false))) true
  ck "map type binders" (decide (binder_map (7, false))) true
  ck "qualified type binders" (decide (binder_qualified ⟨#[], {}, #[]⟩)) true

open CelCorpus in
private def checkHintedCollections (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for ok in [true, false] do
    let tiers : Std.HashMap Int64 CelTest.Tier := .ofList [(if ok then 0 else 4294967296, .BASIC)]
    let items : Array CelTest.Tier := #[if ok then .TIER_UNSPECIFIED else .BASIC]
    ck "enum map keys retain all 64 bits" (decide (enum_keys (tiers, false))) ok
    ck "nested key comparison" (decide (enum_nested (tiers, false))) ok
    ck "enum array elements" (decide (enum_items (items, false))) ok
    ck "enum map membership" (decide (enum_member_key (tiers, false))) ok
    ck "enum array membership" (decide (enum_member_item (items, false))) ok
    ck "enum lookup by wide key" (decide (enum_bound_key (tiers, false))) (!ok)
    ck "filtered enum map keys" (decide (enum_filtered (tiers, false))) (!ok)
    ck "enum and integer arrays" (decide (enum_int (items, #[0]))) ok
    let wide : Std.HashMap Int64 Int32 := .ofList [(if ok then 3000000000 else -1294967296, 0)]
    ck "wide key" (decide (wide_key (wide, false))) ok
    ck "wide key in list" (decide (wide_key_member (wide, false))) ok
    let ints : Array Int32 := #[0, if ok then -1 else 1]
    ck "unsigned comparison on signed storage" (decide (mixed_sign (ints, false))) ok
    ck "signed comparison first" (decide (mixed_sign_rev (ints, false))) ok
    ck "signed element in list comparison" (decide (list_key_eq (ints, false))) ok
    ck "signed element in membership" (decide (list_key_in (ints, false))) ok
    ck "signed element after indexing" (decide (list_key_index (ints, false))) ok
    let names : Std.HashMap UInt32 String := .ofList [(if ok then 1 else 2, "ok")]
    ck "bound key with arithmetic" (decide (string_index (names, false))) ok
    ck "bound lookup first" (decide (string_index_rev (names, false))) ok
    ck "arithmetic fixes key domain" (decide (string_order (names, false))) ok
    ck "conditional key" (decide (branch_keys (names, ok))) ok
    let flags : Std.HashMap UInt32 Bool := if ok then .ofList [(1,true)] else {}
    ck "Boolean lookup" (decide (bool_index (flags, false))) ok
    let keyed : Std.HashMap UInt32 Bool := .ofList [(if ok then 1 else 2, true)]
    ck "floating witness for integer key" (decide (bool_double (keyed, false))) ok
    ck "key as map value" (decide (key_as_value (keyed, false))) ok
    ck "key in map literal" (decide (key_in_map (keyed, false))) ok
    ck "lookup after identity map" (decide (identity_keys (flags, false))) ok
    ck "filtered key lookup" (decide (filtered_bool (flags, false))) ok
    ck "Boolean lookup value" (decide (bool_values (.ofList [(1,ok)], false))) ok
    ck "negated Boolean lookup" (decide (negated_values (.ofList [(1,ok)], false))) (!ok)

    let nan := Float32.ofBits 0x7fc00000
    let a := if ok then Float32.ofBits 0 else nan
    let b := if ok then Float32.ofBits 0x80000000 else nan
    ck "binary32 arrays" (decide (same_floats (#[a], #[b]))) ok
    ck "binary32 array inequality" (decide (diff_floats (#[a], #[b]))) (!ok)
    ck "binary32 and binary64 arrays" (decide (wide_floats (#[a], #[b.toFloat]))) ok
    ck "binary32 map values" (decide (float_map (.ofList [(true,a)], .ofList [(true,b)]))) ok
    let n : Int64 := if ok then -1 else 4294967295
    ck "wide arrays" (decide (wide_array (#[-1], #[n]))) ok
    ck "wide array inequality" (decide (diff_array (#[-1], #[n]))) (!ok)
    ck "wide unsigned arrays" (decide (wide_uints (#[0], #[if ok then 0 else 4294967296]))) ok
    ck "mixed signedness" (decide (mixed_numbers (#[if ok then 1 else -1], #[1]))) ok
    let left : Std.HashMap String Int32 := .ofList [("x",-1), ("y",2)]
    let right : Std.HashMap String Int64 := .ofList [("y",2), ("x",n)]
    ck "reordered map" (decide (wide_map (left, right))) ok
    ck "reordered map inequality" (decide (diff_map (left, right))) (!ok)
    ck "one explicit key hint" (decide (mixed_hint_maps (left, right))) ok
    ck "wide map keys" (decide (wide_keys (.ofList [(-1,2)], .ofList [(n,2)]))) ok
  ck "sequence order" (decide (wide_array (#[1,2], #[2,1]))) false
  ck "map keys matter" (decide (wide_map (.ofList [("a",1)], .ofList [("b",1)]))) false
  ck "distinct key domains" (decide (bool_string_keys (.ofList [(true,1)], .ofList [("true",1)]))) false
  ck "numeric string key" (decide (string_int_keys (.ofList [("1",1)], .ofList [(1,1)]))) false
  ck "both maps empty" (decide (string_int_keys ({}, {}))) true
  ck "empty map versus array" (decide (map_array ({}, #[]))) false
  ck "equivalent sequences" (decide (array_list (#[1,2], [1,2]))) true
  let p := (((0 : Int64), false), false)
  ck "discarded field" (decide (null_erased p)) true
  ck "discarded equality" (decide (null_erased_eq p)) false
  ck "reversed null" (decide (null_erased_rev p)) true
  ck "discarded map" (decide (null_erased_map p)) false
  ck "nested lists" (decide (null_erased_nested p)) true
  ck "nested map values" (decide (null_erased_values p)) true
  ck "live field still supplies type" (decide (null_erased_live p)) true
  ck "failed lookup survives erasure" (decide (null_erased_guard p)) false
  ck "masked division still sees field" (decide (null_erased_masked p)) true

open CelCorpus in
private def checkOperands (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let high : UInt32 := 4294967295
  let names : Std.HashMap UInt32 String := .ofList [(high,"x")]
  ck "double a uint32 key" (decide (key_double_lt (names, false))) false
  ck "subtract a uint32 key" (decide (key_minus (names, false))) true
  ck "uint negation errors" (decide (key_uint_neg (names, false))) false
  ck "uint error survives negation" (decide (key_uint_neg_not (names, false))) false
  ck "disjunction absorbs uint error" (decide (key_uint_neg_mask (names, false))) true
  ck "doubling with bool values" (decide (key_double_gt (.ofList [(high,true)], false))) true
  ck "square at 64 bits" (decide (key_square (.ofList [(high,true)], false))) true
  ck "signed negation at 64 bits" (decide (key_negate (.ofList [(-2147483648,"")], false))) true
  let overflow : Std.HashMap UInt64 String := .ofList [(18446744073709551615,"x")]
  ck "overflow under negation" (decide (key_checked (overflow, false))) false
  ck "absorbed overflow" (decide (key_checked_mask (overflow, false))) true
  for ok in [true,false] do
    let k : UInt32 := if ok then 1 else 0
    let tiers : Std.HashMap UInt32 CelTest.Tier := .ofList [(k,.BASIC)]
    ck "key sum with enum values" (decide (key_double_eq (tiers, false))) (!ok)
    ck "division by key" (decide (key_divide (tiers, false))) ok
    ck "remainder by key" (decide (key_modulo (.ofList [(k,7)], false))) ok
    ck "computed key" (decide (key_computed (.ofList [(if ok then 0 else high,true)], false))) ok
    let wide : Std.HashMap Int64 CelTest.Tier := .ofList [(if ok then 0 else 4294967296,.BASIC)]
    ck "wide key below enum" (decide (key_enum_lt (wide, false))) ok
    ck "enum below wide key" (decide (key_enum_ge (wide, false))) (!ok)
    let s := if ok then "xy" else "xx"
    let m : Std.HashMap String Int32 := .ofList [(s,42)]
    ck "key membership" (decide (self_member (m, false))) true
    ck "key equality" (decide (self_key (m, false))) true
    ck "key inequality" (decide (self_key_ne (m, false))) false
    ck "string key as both arguments" (decide (self_string (m, false))) true
    ck "boolean key as operand" (decide (self_logic (.ofList [(ok,0)], false))) true
    ck "filtered key containment" (decide (self_contains (m, false))) true
    ck "boolean keys" (decide (self_bool (.ofList [(ok,0)], false))) true
    ck "string keys with enum values" (decide (self_enum (.ofList [(s,.BASIC)], false))) true
    ck "byte elements" (decide (self_bytes (#[s.toUTF8], false))) true
    ck "string concatenation order" (decide (self_concat (#[s], false))) false
    ck "string concatenation" (decide (string_concat (#[s], false))) ok
    ck "byte concatenation" (decide (bytes_concat (#[s.toUTF8], false))) ok
    ck "array concatenation" (decide (array_concat (#[#[if ok then 2 else 1]], false))) ok
    ck "string key methods" (decide (key_prefix (m, false))) ok
    ck "byte methods" (decide (item_bytes (#[s.toUTF8], false))) ok
    let txt := if ok then "\u00a0XÉ\u2003" else "Xé"
    ck "trim and ASCII lowercase" (decide (key_trim (.ofList [(txt,true)], false))) ok
  for x in [(0 : Float32), 1, Float32.ofBits 0x7f800000, Float32.ofBits 0x7fc00000] do
    let arg := (#[x], false)
    ck "IEEE element reflexivity" (decide (self_float arg)) (!x.isNaN)
    ck "isNan after unsigned" (decide (iter_nan arg)) (x == 0 || x.isNaN)
    ck "isNan before unsigned" (decide (iter_nan_rev arg)) (x == 0 || x.isNaN)
    ck "isInf after unsigned" (decide (iter_inf arg)) (x == 0 || x.isInf)
    ck "isInf before unsigned" (decide (iter_inf_rev arg)) (x == 0 || x.isInf)
    ck "isFinite after unsigned" (decide (iter_finite arg)) x.isFinite
    ck "isFinite before unsigned" (decide (iter_finite_rev arg)) x.isFinite
    ck "sum classification" (decide (iter_sum_inf arg)) (x == 0 || x.isInf)
    ck "indexed classification" (decide (iter_index_nan arg)) (x == 0 || x.isNaN)

open CelCorpus in
private def checkNested (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for empty in [true,false] do
    let entries := fun {κ α : Type} (k : κ) (v : α) => if empty then [] else [(k,v)]
    let s : Std.HashMap String Int32 := .ofList (entries "x" 1)
    let i : Std.HashMap Int32 Int32 := .ofList (entries (-1) 1)
    let l : Std.HashMap Int64 Int32 := .ofList (entries 3000000000 1)
    let u : Std.HashMap UInt32 String := .ofList (entries 1 "x")
    let w : Std.HashMap UInt64 Bool := .ofList (entries 1 true)
    let b : Std.HashMap Bool Int32 := .ofList (entries true 1)
    ck "empty string map" (decide (empty_string (s, false))) empty
    ck "empty int32 map" (decide (empty_int32 (i, false))) empty
    ck "empty int64 map" (decide (empty_int64 (l, false))) empty
    ck "empty uint32 map" (decide (empty_uint32 (u, false))) empty
    ck "empty uint64 map" (decide (empty_uint64 (w, false))) empty
    ck "empty bool map" (decide (empty_bool (b, false))) empty
    ck "nonempty string map" (decide (empty_string_ne (s, false))) (!empty)
    ck "nonempty int32 map" (decide (empty_int32_ne (i, false))) (!empty)
    ck "nonempty int64 map" (decide (empty_int64_ne (l, false))) (!empty)
    ck "nonempty uint32 map" (decide (empty_uint32_ne (u, false))) (!empty)
    ck "nonempty uint64 map" (decide (empty_uint64_ne (w, false))) (!empty)
    ck "nonempty bool map" (decide (empty_bool_ne (b, false))) (!empty)
    ck "nested empty map" (decide (nest_empty (s, false))) empty
    ck "deep empty map reversed" (decide (nest_empty_rev (l, false))) (!empty)
    ck "empty map value reversed" (decide (map_empty_rev (u, false))) empty
  let nan := Float32.ofBits 0x7fc00000
  for (a,b,eq) in [(nan,nan,false), (0,Float32.ofBits 0x80000000,true), (1,2,false)] do
    let maps := (Std.HashMap.ofList [("x",a.toFloat), ("y",1)], Std.HashMap.ofList [("y",1), ("x",b.toFloat)])
    let arrays := (#[a], #[b])
    ck "list of maps" (decide (nest_map_eq maps)) eq
    ck "list of maps inequality" (decide (nest_map_ne maps)) (!eq)
    ck "nested list of maps" (decide (nest_map_deep maps)) eq
    ck "map of maps" (decide (nest_map_values maps)) eq
    ck "map membership in list" (decide (nest_map_in maps)) eq
    ck "concatenated lists of maps" (decide (nest_map_append maps)) eq
    ck "concatenation with empty arrays" (decide (nest_map_nil maps)) eq
    ck "concatenation with empty maps" (decide (nest_map_empty maps)) eq
    ck "list of arrays" (decide (nest_array_eq arrays)) eq
    ck "list of arrays inequality" (decide (nest_array_ne arrays)) (!eq)
    ck "nested list of arrays" (decide (nest_array_deep arrays)) eq
    ck "map of arrays" (decide (nest_array_values arrays)) eq
    ck "array membership in list" (decide (nest_array_in arrays)) eq

open CelCorpus in
private def checkConversions (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for s in ["bad", "1e9999", "1.5", "-0.0"] do
    let m : Std.HashMap String Int32 := .ofList [(s, 7)]
    let zero := s == "-0.0"
    let pos := s == "1.5"
    let arg := (m, false)
    ck "double key" (decide (key_double_zero arg)) zero
    ck "negated double key" (decide (key_double_not arg)) pos
    ck "double null" (decide (key_double_null arg)) false
    ck "double non-null" (decide (key_double_valid arg)) (zero || pos)
    ck "derived empty sequences" (decide (sparse_derived_empty arg)) true
    ck "empty comparison guard" (decide (sparse_empty_guard arg)) (zero || pos)
    ck "negated empty comparison" (decide (sparse_empty_guard_not arg)) (zero || pos)
    ck "negated empty membership" (decide (sparse_empty_in arg)) (zero || pos)
    ck "double error absorption" (decide (key_double_mask arg)) (pos || s == "bad")
    ck "filtered double key" (decide (key_double_copy arg)) pos
    ck "map value conversion" (decide (key_double_select arg)) zero
    for c in [true, false] do
      ck "conditional conversion" (decide (key_double_cond (m, c))) zero
  for (s,one) in [("e", true), ("é", false)] do
    let arg : Std.HashMap String ByteArray × Bool := (.ofList [(s, {})], false)
    ck "UTF-8 byte length" (decide (key_utf8 arg)) one
    ck "UTF-8 vs code points" (decide (key_utf8_size arg)) (!one)
    ck "UTF-8 round trip" (decide (key_roundtrip (.ofList [(s, 1)], false))) true
  for (s,valid) in [("e".toUTF8, true), ("é".toUTF8, true), (ByteArray.mk #[255], false)] do
    ck "raw bytes" (decide (byte_identity (#[s], false))) true
    ck "UTF-8 validity" (decide (byte_text (#[s], false))) valid
    ck "UTF-8 validity under negation" (decide (byte_text_not (#[s], false))) (s == "e".toUTF8)
  for (s,i,u) in [("0",true,true), ("bad",false,false), ("-1",true,false),
      ("9223372036854775808",false,true), ("18446744073709551616",false,false)] do
    let arg : Std.HashMap String Bool × Bool := (.ofList [(s, false)], false)
    ck "signed key text" (decide (key_int arg)) (s == "0")
    ck "unsigned key text" (decide (key_uint arg)) (s == "0")
    ck "signed text range" (decide (key_int_valid arg)) i
    ck "unsigned text range" (decide (key_uint_valid arg)) u
  for (f,i,u) in [(-1.5,true,false), (0.5,true,true), (9223372036854775808.0,false,true),
      (18446744073709551616.0,false,false), (Float.ofBits 0x7ff8000000000000,false,false)] do
    ck "double to int range" (decide (float_int_valid (#[f], false))) i
    ck "double to uint range" (decide (float_uint_valid (#[f], false))) u
  for s in ["True", "0", "invalid"] do
    let arg : Std.HashMap String Int32 × Bool := (.ofList [(s, 0)], false)
    ck "Boolean key text" (decide (key_bool arg)) (s == "True")
    ck "negated Boolean key text" (decide (key_bool_not arg)) (s == "0")
  for ok in [true, false] do
    ck "Boolean to text" (decide (key_bool_text (.ofList [(ok, 0)], false))) ok
    ck "integer to text" (decide (key_int_text (.ofList [(if ok then 4294967296 else 0, "")], false))) ok
    ck "map key to double" (decide (key_double_real (.ofList [(if ok then 1 else 0, true)], false))) ok
    ck "float to double" (decide (key_double_float (#[if ok then 1.5 else 0], false))) ok
    ck "uint to int" (decide (key_unsigned_int (.ofList [(if ok then 0 else 18446744073709551615, "")], false))) ok
    ck "int to uint" (decide (key_signed_uint (.ofList [(if ok then 0 else -1, "")], false))) ok
    let text := fun s => (Std.HashMap.ofList [(if ok then s else "bad", (0 : Int32))], false)
    ck "duration key" (decide (key_duration (text "1s"))) ok
    ck "timestamp key" (decide (key_timestamp (text "1970-01-01T00:00:00Z"))) ok

open CelCorpus in
private def checkMembership (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Both integers round to the same binary64 value. Only one is a map hit.
  for i in [(9007199254740992 : Int64), 9007199254740993] do
    let exact := i == 9007199254740992
    let signed : Std.HashMap Int64 Int32 := .ofList [(i, 7)]
    ck "exact signed key" (decide (find_int64 (signed, false))) exact
    ck "exact declared key" (decide (find_known_map (signed, false))) exact
    ck "exact enum-valued key" (decide (find_enum_map (.ofList [(i, .BASIC)], false))) exact
    ck "exact unsigned key" (decide (find_uint64 (.ofList [(i.toUInt64, "")], false))) exact
    ck "rounded array equality" (decide (find_array (#[i], false))) true
    ck "rounded list equality" (decide (find_list ([i.toUInt64], false))) true
    ck "rounded filtered keys" (decide (find_keys_list (signed, false))) true
    let blobs : Std.HashMap Int64 ByteArray := .ofList [(i, ByteArray.empty)]
    ck "converted key in singleton" (decide (find_converted_in_list (blobs, false))) true
    ck "converted key in source map" (decide (find_converted_in_map (blobs, false))) exact
    let arg := (#[(9007199254740992.0 : Float)], Std.HashMap.ofList [(i, true)])
    ck "float key membership" (decide (cross_float arg)) exact
    ck "float key lookup" (decide (index_double arg)) exact
  ck "fractional key" (decide (find_fraction (.ofList [(1, 1)], false))) true
  ck "negative unsigned key" (decide (find_negative (.ofList [(18446744073709551615, "")], false))) true
  ck "integer key vs text" (decide (sparse_string_in_number (.ofList [(1, 0)], false))) false
  ck "text key vs integer" (decide (sparse_number_in_string (.ofList [("1", 0)], false))) false
  let named : Std.HashMap String Int32 := .ofList [("k", 0), ("1", 1), ("false", 2)]
  ck "dynamic number in text keys" (decide (find_number_in_keys (.ofList [("1", 0)], false))) false
  ck "dynamic Boolean in text keys" (decide (find_bool_in_keys (.ofList [("true", 0)], false))) false
  ck "dynamic number in text" (decide (find_number_in_text (#["1"], false))) false
  ck "dynamic text in numbers" (decide (find_text_in_numbers (#[1], false))) false
  let numbers : Std.HashMap UInt32 String × Bool := (.ofList [(1, "")], false)
  ck "key vs dynamic Boolean" (decide (dynamic_opposite numbers)) false
  ck "nested text vs key" (decide (dynamic_nested numbers)) true
  ck "key in dynamic text list" (decide (dynamic_search numbers)) false
  ck "dynamic list of keys" (decide (dynamic_contains numbers)) false
  ck "dynamic map miss under negation" (decide (dynamic_miss numbers)) false
  ck "dynamic miss after has" (decide (sparse_other_domain (named, false))) true
  ck "dynamic index error after has" (decide (sparse_other_index (named, false))) false
  let mixed : Std.HashMap UInt32 String × Std.HashMap String Bool := (.ofList [(1, "")], .ofList [("1", false)])
  ck "cross-domain lookup under negation" (decide (sparse_dynamic_index mixed)) false
  ck "cross-domain membership under negation" (decide (sparse_dynamic_miss mixed)) true
  ck "unsigned overflow" (decide (find_uint_over (.ofList [(0, "")], false))) true
  ck "signed overflow" (decide (find_int_over (.ofList [(0, true)], false))) true
  for hit in [true, false] do
    let s := if hit then "é" else "x"
    let arg : Array Float32 × Std.HashMap Int32 Bool := (#[if hit then 1 else 1.5], .ofList [(1, true)])
    ck "binary32 checked index" (decide (sparse_float_index arg)) hit
    ck "binary32 exact key" (decide (sparse_float_find arg)) hit
    let a : Std.HashMap String Int32 := .ofList [(s, 7)]
    let b := Std.HashMap.ofList [("é", true)]
    ck "string membership" (decide (find_string (a, false))) hit
    ck "Boolean membership" (decide (find_bool (.ofList [(!hit, "")], false))) hit
    ck "cross keys" (decide (cross_keys (a,b))) hit
    ck "cross keys reversed" (decide (cross_keys_rev (a,b))) hit
    ck "cross filters" (decide (cross_filters (a,b))) hit
    ck "array in map" (decide (cross_arrays (#[s], b))) hit
    ck "map in array" (decide (cross_arrays_rev (#[s], b))) hit
    ck "typed string index" (decide (index_cross (a,b))) hit
    ck "negated typed index" (decide (index_cross_not (a, .ofList [("é",false)]))) hit
    let signed : Std.HashMap Int64 String := .ofList [(4294967295, "")]
    let unsigned : Std.HashMap UInt32 String := .ofList [(4294967295, "")]
    let target : Std.HashMap Int64 Bool := .ofList [(if hit then 4294967295 else -1, true)]
    ck "integer membership" (decide (cross_integers (signed,target))) hit
    ck "mixed integer membership" (decide (cross_mixed (unsigned,target))) hit
    ck "typed integer index" (decide (index_signed (signed,target))) hit
    ck "widening index" (decide (index_widen (unsigned,target))) hit
    ck "narrowing index" (decide (index_narrow (target, .ofList [(4294967295,true)]))) hit
    ck "Boolean index" (decide (index_bool_key (.ofList [(hit,"")], .ofList [(true,true)]))) hit
    let indices : Std.HashMap UInt32 String := .ofList [(if hit then 1 else 2, "")]
    ck "array index" (decide (index_array (indices, #[false,true]))) hit
    ck "list index" (decide (index_list (indices, [false,true]))) hit
    ck "negated array index" (decide (index_array_not (indices, #[true,false]))) hit
    let lists : Std.HashMap UInt32 (Array Int32) := .ofList [(if hit then 1 else 2, #[1])]
    ck "ordered key of array-valued map" (decide (dynamic_order (lists, false))) hit
    ck "key vs dynamic list" (decide (dynamic_shape (lists, false))) false

open CelCorpus in
private def checkSiblings (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for k in ["a", "x", "other"] do
    let m : Std.HashMap String Int32 := .ofList [(k, 0)]
    let p := (m, false)
    ck "list trailing evidence" (decide (sibling_list p)) true
    ck "list leading evidence" (decide (sibling_list_rev p)) true
    ck "list third sibling" (decide (sibling_list_last p)) true
    ck "map key" (decide (sibling_key p)) (k != "a")
    ck "reversed map key" (decide (sibling_key_rev p)) (k != "a")
    ck "map value" (decide (sibling_val p)) (k == "x")
    ck "reversed map value" (decide (sibling_val_rev p)) (k == "x")
    for c in [true,false] do
      ck "conditional arm" (decide (sibling_arm (m,c))) (c || k == "x")
      ck "other arm" (decide (sibling_arm_rev (m,c))) (!c || k == "x")
    ck "nested siblings" (decide (sibling_deep p)) true
    ck "nested map siblings" (decide (sibling_deep_map p)) true
    let pair := (m, Std.HashMap.ofList [("y", true)])
    ck "two unknown siblings" (decide (sibling_sources pair)) true
    ck "two unknown siblings reversed" (decide (sibling_sources_rev pair)) true
    ck "empty sibling" (decide (sparse_empty_opposite p)) true
    ck "empty membership" (decide (sparse_empty_search p)) true
    ck "reassembled keys" (decide (sparse_mapped_search p)) true
    ck "literal map with a bound key" (decide (sparse_map_literal (.ofList [(k, 0)], false))) true
    ck "string evidence last" (decide (sparse_two_keys (.ofList [(k, "")], m))) true
    let linked : Std.HashMap String Int64 × Std.HashMap String UInt32 :=
      (.ofList [("x", 0)], .ofList [(k, 0)])
    ck "linked siblings" (decide (sparse_linked linked)) (k == "x")
    ck "linked siblings reversed" (decide (sparse_linked_rev linked)) (k == "x")
  ck "promoted siblings" (decide (sparse_promoted_siblings (.ofList [(4294967295, true)], false))) true
  ck "enum values preserve keys" (decide (sparse_nested_key (.ofList [(4294967295, #[.BASIC])], false))) true
  let text : Std.HashMap String (Array Int32) := .ofList [("", #[])]
  ck "empty text vs list" (decide (sparse_key_vs_list (text, false))) false
  ck "empty text vs map" (decide (sparse_key_vs_map (text, false))) false
  ck "empty map vs list" (decide (sparse_map_vs_list (#[{}], false))) false
  ck "empty map matches" (decide (sparse_map_empty (#[{}], false))) true
  ck "empty list vs map" (decide (sparse_list_vs_map (#[#[]], false))) false
  ck "empty list matches" (decide (sparse_list_empty (#[#[]], false))) true
  for b in [true, false] do
    let tier : CelTest.Tier := if b then .BASIC else .PREMIUM
    ck "enum elements" (decide (sparse_nested_enum (#[#[tier]], false))) b
    ck "enum numeric siblings" (decide (sparse_enum_siblings (#[tier], false))) b
    let array : Array (Array Int32) := #[#[if b then 1 else 2]]
    ck "nested array siblings" (decide (sparse_inner_list (array, false))) b
    ck "array siblings in map" (decide (sparse_inner_pair (array, false))) b
    let maps : Array (Std.HashMap String Int32) := #[.ofList [("a", if b then 1 else 2)]]
    ck "map and map literal" (decide (sparse_inner_map (maps, false))) b
    for c in [true,false] do
      ck "map arm" (decide (sparse_inner_branch (maps,c))) (b || !c)
      ck "map arm reversed" (decide (sparse_inner_branch_rev (maps,c))) (b || c)
    ck "empty conditional arm" (decide (sparse_empty_arm (.ofList [("x", 0)], b))) (!b)
    ck "Boolean key as predicate" (decide (sparse_bool_predicate (.ofList [(b, !b)], false))) b
    let arg : Std.HashMap Bool String × Bool := (.ofList [(b, "")], false)
    ck "prefix strictness" (decide (sparse_prefix_strict arg)) (!b)
    ck "port requirement" (decide (sparse_host arg)) true
    let ver : Std.HashMap Int64 Bool × Bool := (.ofList [(if b then 4 else 6, true)], false)
    ck "prefix IP version" (decide (sparse_prefix_family ver)) b
    ck "numeric method arguments" (decide (sparse_version ver)) b
    ck "substring arguments" (decide (sparse_substring (.ofList [(if b then "a" else "b", 0)], false))) b

open CelCorpus in
private def checkOverloads (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- An unsupported conversion is neither true nor false, even when the
  -- predicate only observes definedness. An empty traversal never calls it.
  for i in [0, 1, -62135596800, 253402300799, -62135596801, 253402300800] do
    let m : Std.HashMap Int64 ByteArray := .ofList [(i, .empty)]
    let valid := -62135596800 ≤ i && i ≤ 253402300799
    for xs in [m, {}] do
      let p := (xs, false)
      for test in [decide (bytes_bad_key p), decide (bytes_bad_key_eq p), decide (bytes_bad_neg p),
                   decide (bytes_bad_neg_eq p), decide (bytes_bad_result p), decide (bytes_bad_inner p),
                   decide (bool_bad_key p), decide (duration_bad_key p), decide (duration_bad_neg p)] do
        ck "no conversion from integer key" test xs.isEmpty
      ck "absorb conversion error" (decide (bytes_bad_mask p)) (xs.isEmpty || i == 0)
      ck "timestamp seconds" (decide (timestamp_seconds p)) (xs.isEmpty || valid)
      ck "timestamp epoch" (decide (timestamp_epoch p)) (xs.isEmpty || i == 0)
      ck "timestamp range" (decide (timestamp_overflow p)) (xs.isEmpty || valid)
    ck "no bytes from integer element" (decide (bytes_id_invalid (#[i], false))) false
    ck "no bool from integer element" (decide (bool_id_invalid (#[i], false))) false
  for s in ["x", "é", "bad", "1s", "1970-01-01T00:00:00Z"] do
    let p : Std.HashMap String ByteArray × Bool := (.ofList [(s, .empty)], false)
    ck "bytes from string" (decide (bytes_text_key p)) true
    ck "negated bytes null test" (decide (bytes_text_neg p)) true
    ck "bytes value" (decide (bytes_text_eq p)) (s == "x")
    ck "parse timestamp" (decide (parse_timestamp p)) (s.endsWith "Z")
    ck "parse duration" (decide (parse_duration p)) (s == "1s")
    ck "timestamp guard" (decide (text_timestamp_guard p)) (s.endsWith "Z")
    ck "duration guard" (decide (text_duration_guard p)) (s == "1s")
  for (b,valid) in [("é".toUTF8,true), (ByteArray.mk #[255],false)] do
    let p := (#[b], false)
    ck "bytes identity" (decide (bytes_identity_key p)) true
    ck "checked UTF-8" (decide (string_bad_bytes p)) valid
    for test in [decide (int_bad_bytes p), decide (uint_bad_bytes p),
                 decide (double_bad_bytes p), decide (bool_bad_bytes p)] do
      ck "invalid bytes conversion" test false
  for b in [false,true] do
    let p := (#[b], false)
    ck "bool identity" (decide (bool_identity_guard p)) true
    for test in [decide (int_bad_bool p), decide (uint_bad_bool p), decide (double_bad_bool p)] do
      ck "invalid bool conversion" test false
  for n in [0, 1] do
    let t := (#[Cel.Timestamp.mk n 0], false)
    let d := (#[Cel.Duration.mk n 0], false)
    ck "timestamp identity" (decide (timestamp_identity t)) (n == 0)
    ck "timestamp dynamic identity" (decide (timestamp_dynamic t)) (n == 0)
    ck "timestamp identity guard" (decide (timestamp_identity_guard t)) true
    ck "duration identity" (decide (duration_identity d)) (n == 1)
    ck "duration dynamic identity" (decide (duration_dynamic d)) (n == 1)
    ck "duration identity guard" (decide (duration_identity_guard d)) true

open CelCorpus in
private def checkSearch (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for s in ["xyz", "x", "y"] do
    let p : Std.HashMap String (Array String) × Bool := (.ofList [(s, #["x"])], false)
    ck "in on a string" (decide (in_text_error p)) false
    ck "negated in on a string" (decide (in_text_error_neg p)) false
    ck "invalid membership guard" (decide (in_text_guard p)) false
    ck "absorb membership error" (decide (in_text_mask p)) (s == "x")
    ck "substring method" (decide (contains_text p)) (s != "y")
    let m : Std.HashMap String Int32 × Bool := (.ofList [(s, 0)], false)
    for test in [decide (literal_index m), decide (literal_field m), decide (literal_index_pair m),
                 decide (literal_field_pair m), decide (literal_has m), decide (literal_through m)] do
      ck "literal key evidence" test (s == "x")
  for m in [Std.HashMap.ofList [("ok","ok")], {}] do
    ck "map contains" (decide (contains_map_error (m, false))) false
    ck "map contains negation" (decide (contains_map_error_neg (m, false))) false
    ck "map contains guard" (decide (contains_map_guard (m, false))) false
  for empty in [true,false] do
    let xs : Array Int32 := if empty then #[] else #[1]
    let ys : Array String := if empty then #[] else #["null"]
    let ss : Std.HashMap String Int32 := if empty then {} else .ofList [("null",0)]
    let ns : Std.HashMap Int64 Int32 := if empty then {} else .ofList [(0,0)]
    for test in [decide (null_in_ints (xs,false)), decide (null_in_texts (ys,false)),
                 decide (null_in_strings (ss,false)), decide (null_in_numbers (ns,false)),
                 decide (null_in_list (xs.toList,false))] do
      ck "null absent" test false
    for test in [decide (null_not_in_ints (xs,false)), decide (null_not_in_texts (ys,false)),
                 decide (null_not_in_strings (ss,false)), decide (null_not_in_numbers (ns,false)),
                 decide (null_not_in_list (xs.toList,false)), decide (null_in_null (xs,false))] do
      ck "null equality" test true
  for i in [1, 2] do
    let m : Std.HashMap UInt32 Int32 := .ofList [(i, 0)]
    ck "numeric index" (decide (literal_number (m,false))) (i == 1)
    ck "unsigned index" (decide (literal_unsigned (m,false))) (i == 1)
    ck "unsigned timestamp" (decide (timestamp_unsigned (m,false))) false
    ck "negated unsigned timestamp" (decide (timestamp_unsigned_neg (m,false))) false
    for j in [1, 2] do
      let pair := (m, Std.HashMap.ofList [(j,(0 : Int32))])
      for test in [decide (linked_list pair), decide (linked_list_other pair),
                   decide (linked_list_rev pair), decide (linked_list_rev_other pair),
                   decide (linked_values pair), decide (linked_arm pair), decide (linked_deep pair)] do
        ck "linked literal operands" test (i == 1)
      ck "linked literal keys" (decide (linked_keys pair)) (i == 1 && i != j)

open CelCorpus in
private def checkNullGuards (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let num : Std.HashMap Int64 String × Bool := (.ofList [(1, "x")], false)
  for test in [decide (key_bad_start num), decide (key_bad_end num), decide (key_bad_pattern num),
               decide (key_bad_substring num), decide (key_bad_size num)] do
    ck "integer key as string receiver" test false
  let flag : Std.HashMap String Bool × Bool := (.ofList [("x", true)], false)
  for test in [decide (key_bad_not flag), decide (key_bad_and flag), decide (key_bad_or flag),
               decide (key_bad_test flag)] do
    ck "string key as condition" test false
  ck "false absorbs type error" (decide (key_masked_and flag)) true
  ck "true absorbs type error" (decide (key_masked_or flag)) true
  let str : Std.HashMap String Int32 × Bool := (.ofList [("x", 1)], false)
  let keys : Std.HashMap Int64 Int32 × Bool := (.ofList [(1, 1)], false)
  for test in [decide (key_bad_rhs keys), decide (key_bad_rhs_contains keys),
               decide (key_bad_inferred keys), decide (key_bad_order keys)] do
    ck "inferred String is not a runtime key declaration" test false
  ck "string argument" (decide (key_text_rhs str)) true
  for test in [decide (key_bad_sub str), decide (key_bad_mul str), decide (key_bad_div str),
               decide (key_bad_mod str), decide (key_bad_neg str), decide (key_bad_add str)] do
    ck "string key as number" test false
  let bytes := (#["xyz".toUTF8], false)
  ck "bytes are not a list" (decide (in_bytes_error bytes)) false
  ck "negated membership on bytes" (decide (in_bytes_error_neg bytes)) false
  for n in [-1, 1] do
    let xs : Array (Array Int32) × Bool := (#[#[n]], false)
    ck "nested contains" (decide (deep_contains xs)) (n == -1)
    ck "nested in" (decide (deep_in xs)) (n == -1)
    let keys := (Std.HashMap.ofList [("x", #[n])], false)
    ck "conditional string key" (decide (key_list_branch keys)) true
    ck "reversed conditional string key" (decide (key_list_branch_rev keys)) true
    let ts := (#[Cel.Timestamp.mk n.toInt64 123000000], false)
    ck "timestamp formatting" (decide (stamp_to_text ts)) (n == -1)
    ck "timestamp to seconds" (decide (stamp_to_int ts)) (n == -1)
    let dur := (#[Cel.Duration.mk 0 n], false)
    ck "duration formatting" (decide (duration_to_text dur)) (n == -1)
    ck "duration to nanos" (decide (duration_to_int dur)) (n == -1)

open CelCorpus in
private def checkReceiverDomains (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- The outer all succeeds on an empty map. With a key, an invalid
  -- overload fails even under negation. An explicit true can absorb it.
  for empty in [true, false] do
    let entry := if empty then [] else [("x", #["a"])]
    let s : Std.HashMap String (Array String) × Bool := (.ofList entry, false)
    for test in [decide (key_list_right s), decide (key_list_left s),
                 decide (key_list_right_neg s), decide (key_list_left_neg s),
                 decide (key_bytes_empty s), decide (key_bad_index s), decide (key_bad_empty_index s)] do
      ck "scalar key as list or bytes" test empty
    for test in [decide (key_bad_all s), decide (key_bad_exists s), decide (key_bad_exists_one s),
                 decide (key_bad_filter s), decide (key_bad_map s), decide (key_bad_filtered_map s),
                 decide (key_bad_all_neg s), decide (key_bad_map_neg s), decide (key_bad_filter_neg s)] do
      ck "non-iterable string key" test empty
    ck "absorbed list error" (decide (key_list_absorb s)) true
    ck "absorbed iteration error" (decide (key_bad_nested_mask s)) true
    ck "empty substring" (decide (key_string_empty s)) true
    let i : Std.HashMap Int64 (Array String) × Bool := (.ofList (entry.map fun (_,v) => (1,v)), false)
    ck "integer key as list" (decide (num_list_bad i)) empty
    ck "non-iterable integer" (decide (num_nested_bad i)) empty
    ck "negated integer iteration" (decide (num_nested_bad_neg i)) empty
    let b : Std.HashMap Bool (Array String) × Bool := (.ofList (entry.map fun (_,v) => (true,v)), false)
    ck "non-iterable Boolean" (decide (bool_nested_bad b)) empty
    ck "negated Boolean iteration" (decide (bool_nested_bad_neg b)) empty
    let m : Std.HashMap String (Std.HashMap String Int32) × Bool :=
      (.ofList (if empty then [] else [("x", .ofList [("x", 1)])]), false)
    ck "scalar has no field" (decide (key_no_field m)) true
    ck "map field read from scalar" (decide (key_bad_select m)) empty
    ck "negated map field read" (decide (key_bad_select_neg m)) empty
    let p : Std.HashMap String (Int64 × Bool) × Bool :=
      (.ofList (if empty then [] else [("x", (1, true))]), false)
    ck "message field read from key" (decide (key_bad_object p)) empty
    ck "negated message field read" (decide (key_bad_object_neg p)) empty
  let xs : Array (Array String) × Bool := (#[#[], #["x"], #["a", "b"]], false)
  for test in [decide (list_empty_both xs), decide (list_empty_null xs), decide (list_nested_walk xs),
               decide (list_nested_quant xs), decide (list_nested_size xs)] do
    ck "iterable array" test true
  ck "arrays have no ordering" (decide (list_bad_comparison xs)) false
  let lists := (xs.1.map Array.toList, false)
  ck "native list append" (decide (native_empty_both lists)) true
  ck "native list iteration" (decide (native_nested lists)) true
  let maps : Array (Std.HashMap String Int32) × Bool := (#[{}, .ofList [("x", 1), ("y", 2)]], false)
  ck "iterate map keys" (decide (nested_map_visit maps)) true
  ck "filter map keys" (decide (inner_map_filter maps)) true
  ck "map field presence" (decide (nested_map_presence maps)) true
  ck "declared field" (decide (actual_field (#[(1, true)], false))) true
  ck "empty bytes" (decide (bytes_empty_both (#[ByteArray.empty, "é".toUTF8], false))) true

open CelCorpus in
private def checkLinkedArithmetic (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let map := fun (k : UInt32) => Std.HashMap.ofList [(k, (7 : Int32))]
  for i in [1, 2] do
    let p := (map i, map 1)
    for test in [decide (pair_add p), decide (pair_sub p), decide (pair_mul p), decide (pair_div p),
                 decide (pair_mod p), decide (pair_add_rev p), decide (pair_sub_rev p),
                 decide (pair_mul_rev p), decide (pair_div_rev p), decide (pair_mod_rev p),
                 decide (pair_swap p), decide (pair_late p), decide (pair_mixed p)] do
      ck "linked arithmetic" test (i == 1)
  ck "linked widening" (decide (pair_max (map 4294967295, map 1))) true
  ck "linked divide by zero" (decide (pair_div (map 1, map 0))) false
  ck "linked subtraction underflow" (decide (pair_sub (map 1, map 2))) false
  ck "empty inner domain" (decide (pair_add (map 2, {}))) true

open CelCorpus in
private def checkPropositionValues (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let p : Int64 × Bool := (0, false)
  for test in [decide (in_prop_bad p), decide (in_prop_neg p), decide (in_prop_null p),
               decide (bytes_prop_bad p), decide (prop_add_neg p), decide (prop_empty p),
               decide (prop_invalid_map p), decide (prop_invalid_filter p)] do
    ck "invalid Boolean operand" test false
  for test in [decide (in_prop_mask p), decide (in_prop_test p), decide (in_prop_div p),
               decide (in_prop_value p), decide (bytes_prop_mask p), decide (bool_prop_true p),
               decide (prop_method p), decide (prop_add p), decide (prop_invalid_all p),
               decide (prop_valid_all p)] do
    ck "Boolean value or absorbed error" test true
  ck "RFC 3339 offset equality" (decide (offset_instant p)) true
  ck "RFC 3339 offset across midnight" (decide (offset_fraction p)) true
  ck "protobuf UTC" (decide (offset_canonical p)) true
  ck "protobuf UTC fraction" (decide (offset_canonical_fraction p)) true

open CelCorpus in
private def checkKeyDomains (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for xs in [#[], #["x".toUTF8]] do
    let p := (xs, false)
    for test in [decide (key_bytes_guard p), decide (key_bytes_null p), decide (key_bytes_neg p),
                 decide (key_bytes_neg_eq p), decide (key_bytes_direct p)] do
      ck "invalid byte key under a null test" test xs.isEmpty
    ck "absorb key error" (decide (key_bytes_absorb p)) true
  for test in [decide (invalid_key_double (#[1.0], false)),
               decide (invalid_key_single (#[1.0], false)),
               decide (invalid_key_nested (#[#[1]], false)),
               decide (invalid_key_list ([[1]], false)),
               decide (invalid_key_dict (#[.ofList [("x", 1)]], false)),
               decide (invalid_key_timestamp (#[Cel.Timestamp.mk 0 0], false)),
               decide (invalid_key_duration (#[Cel.Duration.mk 1 0], false)),
               decide (key_null_bad 0), decide (key_bad_live 0)] do
    ck "invalid key domain" test false
  ck "absorb null key error" (decide (key_bad_mask 0)) true
  for test in [decide (valid_key_string (.ofList [("x", 1)], false)),
               decide (valid_key_signed (.ofList [(4294967296, ByteArray.empty)], false)),
               decide (valid_key_unsigned (.ofList [(4294967295, 0)], false)),
               decide (valid_key_bool (.ofList [(false, 1), (true, 0)], false)),
               decide (valid_key_i32 (#[-1, Int32.maxValue], false)),
               decide (valid_key_u64 (#[18446744073709551615], false))] do
    ck "admissible key round trip" test true

open CelCorpus in
private def checkCollectionKinds (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for x in ["x", "y", ""] do
    let m : Std.HashMap String String × Bool := (.ofList (if x.isEmpty then [] else [("a", x)]), false)
    let a := (if x.isEmpty then #[] else #[x], false)
    ck "map vs literal map" (decide (sparse_map_map_eq m)) (x == "x")
    ck "map inequality" (decide (sparse_map_map_ne m)) (x != "x")
    ck "array vs literal list" (decide (sparse_array_list_eq a)) (x == "x")
    ck "nested array" (decide (sparse_array_nested a)) (x == "x")
    ck "array inequality" (decide (sparse_array_list_ne a)) (x != "x")
    ck "reverse array inequality" (decide (sparse_array_list_rev a)) (x != "x")
    for test in [decide (sparse_map_list_eq m), decide (sparse_map_nested m),
                 decide (sparse_array_map_eq a)] do
      ck "map and list equality" test false
    for test in [decide (sparse_map_list_ne m), decide (sparse_map_list_rev m),
                 decide (sparse_array_map_ne a), decide (mixed_shape_map a),
                 decide (mixed_shape_list (.ofList [("a", 1)], false))] do
      ck "map and list inequality" test true

open CelCorpus in
private def checkDynamicPairs (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m := fun (k : String) => Std.HashMap.ofList [(k, (1 : Int32))]
  let b := fun (k : Bool) => Std.HashMap.ofList [(k, (1 : Int32))]
  for p in [(m "x", b true), (m "y", b true), (m "x", b false), ({}, b true), (m "x", {})] do
    let empty := p.1.isEmpty || p.2.isEmpty
    for test in [decide (dynamic_pair_add p), decide (dynamic_pair_sub p),
                 decide (dynamic_pair_mul p), decide (dynamic_pair_div p),
                 decide (dynamic_pair_mod p), decide (dynamic_pair_rev p)] do
      ck "independent domains" test (empty || (p.1.contains "x" && p.2.contains true))
    ck "invalid dynamic addition" (decide (dynamic_pair_error p)) empty
    ck "negated dynamic addition" (decide (dynamic_pair_neg p)) empty
  ck "dynamic string addition" (decide (dynamic_pair_valid (m "x", m "x"))) true
  ck "dynamic string sum" (decide (dynamic_pair_valid (m "x", m "y"))) false

open CelCorpus in
private def checkEnumSequences (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let samples : List (Array CelTest.Tier) :=
    [#[], #[.BASIC], #[.PREMIUM, .BASIC], #[.BASIC, .BASIC], #[.«Unknown.Value» (-1)]]
  for xs in samples do
    let p := (xs, false)
    let ns := xs.map (·.toInt32)
    ck "dynamic enum uniqueness" (decide (enum_dyn_unique p)) (ns.toList.eraseDups.length == ns.size)
    ck "dynamic enum contains" (decide (enum_dyn_contains p)) (ns.contains 1)
    ck "dynamic enum membership" (decide (enum_dyn_in p)) (ns.contains 1)
    ck "dynamic enum equality" (decide (enum_dyn_list p)) (ns == #[1])
    ck "dynamic enum append" (decide (enum_dyn_concat p)) (ns == #[1])
    ck "dynamic enum lookup" (decide (enum_dyn_index p)) (ns[0]? == some 1)
    ck "negated enum lookup" (decide (enum_dyn_index_neg p)) (ns[0]?.any (· != 1))
    ck "unknown enum number" (decide (enum_dyn_unknown p)) (ns.contains (-1))

open CelCorpus in
private def checkDynamicFields (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for empty in [true, false] do
    let m : Std.HashMap String (Int64 × Bool) × Bool :=
      (.ofList (if empty then [] else [("x", (1, false))]), false)
    let deep : Std.HashMap String ((Bool × Int64) × Bool) × Bool :=
      (.ofList (if empty then [] else [("x", ((false, 1), false))]), false)
    for test in [decide (key_live m), decide (key_live_neg m), decide (key_live_has m),
                 decide (key_deep deep), decide (key_deep_has deep)] do
      ck "map key has no product field" test empty
    ck "absorb missing projection" (decide (key_live_absorb m)) true
    ck "absent key field" (decide (key_live_absent m)) true
    ck "map missing projection" (decide (key_live_map m)) false
    ck "filter missing projection" (decide (key_live_filter m)) false
  for ns in ([#[], #[-1], #[0], #[1], #[-1, 1]] : List (Array Int64)) do
    let a := (ns.map (·, false), false)
    let deep := (ns.map (fun n => ((false, n), false)), false)
    ck "read row field" (decide (row_live a)) (ns.all (· >= 0))
    ck "negate row test" (decide (row_live_neg a)) (ns.all (· < 0))
    ck "absorb row test" (decide (row_live_absorb a)) true
    ck "row has field" (decide (row_live_has a)) true
    ck "row lacks field" (decide (row_live_absent a)) ns.isEmpty
    ck "map row field" (decide (row_live_map a)) (ns.size == 1)
    ck "filter row field" (decide (row_live_filter a)) (ns.any (· > 0))
    ck "nested row field" (decide (row_deep deep)) (ns.all (· >= 0))
    ck "nested row presence" (decide (row_deep_has deep)) true
  ck "missing row field" (decide (row_missing (#[(7, false)], false))) false
  ck "missing row presence" (decide (row_missing_has (#[(7, false)], false))) true
  for present in [false, true] do
    let x : CelTest.Helpers := { encode_ := if present then 1 else 0 }
    let s : CelTest.Shipment := ⟨"", if present then some "" else none, none, none⟩
    ck "protobuf presence getter" (decide (row_getter (#[x], false))) present
    ck "optional field presence" (decide (row_optional (#[s], false))) present
    ck "negated Boolean projection" (decide (row_disabled (#[⟨1, present⟩], false))) (!present)

open CelCorpus in
private def checkUntypedKeys (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for s in ["", "x", "é"] do
    let p := (s.toUTF8, false)
    for test in [decide (raw_key_size p), decide (raw_key_guard p), decide (raw_key_dyn p),
                 decide (raw_key_wrapped p), decide (raw_key_neg p), decide (raw_key_equal p),
                 decide (raw_key_value p), decide (raw_key_invalid_lookup p)] do
      ck "unhinted byte key" test false
    ck "absorb invalid unhinted key" (decide (raw_key_absorb p)) true
    ck "unhinted string key" (decide (raw_key_string (s, false))) true
    ck "unhinted string lookup" (decide (raw_key_lookup (s, false))) (s == "x")
    ck "invalid first key" (decide (raw_keys_invalid p)) false
    ck "invalid last key under negation" (decide (raw_keys_reverse p)) false
    ck "absorb mixed key error" (decide (raw_keys_absorb p)) true
    for b in [true, false] do
      ck "string and Boolean keys" (decide (raw_keys_success (s, b))) true
      ck "lookup in both orders" (decide (raw_keys_both (s, b))) true
  for xs in [#[], #["x".toUTF8], #["é".toUTF8]] do
    ck "sparse first key" (decide (key_pair_first (xs, false))) xs.isEmpty
    ck "sparse last key" (decide (key_pair_last (xs, false))) xs.isEmpty
  for i in [(9007199254740992 : Int64), 9007199254740993] do
    ck "mixed key dot selection" (decide (raw_keys_known (i, false))) true
    ck "exact mixed key lookup" (decide (raw_keys_exact (i, false))) (i == 9007199254740992)
  ck "full unsigned key" (decide (raw_keys_unsigned (18446744073709551615, false))) true
  ck "wide signed key" (decide (raw_key_int (4294967296, false))) true
  ck "unsigned key" (decide (raw_key_uint (4294967295, false))) true
  ck "Boolean key" (decide (raw_key_bool (false, false))) true
  ck "floating point key" (decide (raw_key_float (1.0, false))) false
  ck "array key" (decide (raw_key_array (#[1], false))) false
  ck "map key" (decide (raw_key_map (.ofList [("x", 1)], false))) false

private structure ComparableRow where
  id : Int64
  active : Bool
  deriving BEq

open CelCorpus in
private def checkRowEquality (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let a : ComparableRow := ⟨1, true⟩
  let b : ComparableRow := ⟨1, false⟩
  ck "record comparison" (CelEq.equal #[a] [a]) true
  ck "record membership" (InMembership.search? #[a] b == some false) true
  let rows : List (Array (Int64 × Bool)) := [#[], #[(1, true)], #[(1, false)], #[(2, true), (1, true)]]
  for xs in rows do
    let p := (xs, false)
    for test in [decide (rows_self_eq p), decide (rows_self_rev p), decide (row_in_self p),
                 decide (row_contains_self p), decide (row_is_self p),
                 decide (list_row_eq (xs.toList, false))] do
      ck "product sequence reflexivity" test true
    ck "product sequence self inequality" (decide (rows_self_ne p)) false
    for ys in rows do
      let pair := (xs, ys)
      ck "row comparison" (decide (rows_pair_eq pair)) (xs == ys)
      ck "row inequality" (decide (rows_pair_ne pair)) (xs != ys)
      ck "nested row comparison" (decide (rows_pair_nested pair)) (xs == ys)
  let tables : List (Std.HashMap String (Int64 × Bool)) :=
    [{}, .ofList [("x", (1, true))], .ofList [("x", (1, false))],
     .ofList [("x", (1, true)), ("y", (2, false))], .ofList [("y", (2, false)), ("x", (1, true))]]
  for m in tables do
    let p := (m, false)
    ck "table self equality" (decide (table_self_eq p)) true
    ck "table self inequality" (decide (table_self_ne p)) false
    ck "reversed table equality" (decide (table_self_rev p)) true
    for n in tables do
      let same := m.size == n.size && m.toList.all fun (k,v) => n[k]? == some v
      ck "table comparison" (decide (table_pair_eq (m,n))) same
      ck "table inequality" (decide (table_pair_ne (m,n))) (!same)
      ck "nested table comparison" (decide (table_pair_nested (m,n))) same
  ck "NaN in a product" (decide (row_nan_eq (#[(0/0, true)], false))) false
  ck "zero in a product" (decide (row_nan_eq (#[(0, true)], false))) true

open CelCorpus in
private def checkMixedEquality (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for xs in [#[], #["x"], #["1"], #["1", "x"], #["x", "1"]] do
    let p := (xs, false)
    for test in [decide (hetero_list_eq p), decide (hetero_list_rev_eq p),
                 decide (hetero_literals_rev p), decide (array_nested_empty p),
                 decide (array_nested_reverse p)] do
      ck "different collection or element type" test false
    for test in [decide (hetero_list_ne p), decide (hetero_list_rev_ne p),
                 decide (hetero_map_ne p), decide (hetero_map_rev p), decide (known_hetero p),
                 decide (hetero_literals p), decide (hetero_literals_lhs p),
                 decide (hetero_lit_match p), decide (hetero_different p)] do
      ck "heterogeneous literal comparison" test true
    ck "same element type" (decide (hetero_same p)) (xs == #["x"])
    ck "same element type reversed" (decide (hetero_same_rev p)) (xs == #["x"])
    ck "unhinted list inequality" (decide (untyped_different p)) true
    ck "unhinted reversed list equality" (decide (untyped_different_rev p)) false
  for k in ["x", "y"] do
    let p := (Std.HashMap.ofList [(k, (7 : Int32))], false)
    ck "key in mixed list" (decide (mixed_key_left p)) (k == "x")
    ck "key in reversed mixed list" (decide (mixed_key_right p)) (k == "x")
    ck "key in mixed values" (decide (mixed_key_value p)) (k == "x")
  for tier in [CelTest.Tier.TIER_UNSPECIFIED, .BASIC, .PREMIUM, .«Unknown.Value» (-1)] do
    ck "enum map value" (decide (mixed_enum_map (.ofList [("x", tier)], false))) (tier.toInt32 == 1)
  for m in [{}, Std.HashMap.ofList [("a", "1")], .ofList [("a", "1"), ("b", "x")]] do
    ck "mixed map values" (decide (hetero_values (m, false))) true
    ck "different map value types" (decide (hetero_dict (m, false))) false
    ck "nested empty map" (decide (map_nested_empty (m, false))) m.isEmpty

open CelCorpus in
private def checkIndependentOperands (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let left := fun (k : String) => Std.HashMap.ofList [(k, #[(1 : Int64)])]
  let right := fun (k : String) => Std.HashMap.ofList [(k, #[true])]
  for p in [(left "x", right "x"), (left "x", right "y"), (left "y", right "x"),
            ({}, right "x"), (left "x", {})] do
    let empty := p.1.isEmpty || p.2.isEmpty
    for test in [decide (disjoint_add p), decide (disjoint_add_lhs p),
                 decide (disjoint_add_rhs p), decide (disjoint_mask p)] do
      ck "independent key domains" test true
    ck "reverse string sum" (decide (disjoint_add_rev p))
      (empty || (p.1.contains "x" && p.2.contains "x"))
    ck "string sum" (decide (disjoint_add_join p))
      (empty || (p.1.contains "x" && p.2.contains "y"))
    for test in [decide (disjoint_add_neg p), decide (disjoint_sub p), decide (disjoint_mul p),
                 decide (disjoint_div p), decide (disjoint_mod p), decide (disjoint_bad_neg p)] do
      ck "invalid or negated string operation" test empty
  for k in [0, (4294967295 : UInt32)] do
    ck "wide key sum" (decide (disjoint_wide (.ofList [(k, #[])], .ofList [(1, #[])]))) (k != 0)
  for b in [false, true] do
    let p := (#[#[(1 : Int64)]], #[#[b]])
    ck "different sequence element types" (decide (disjoint_sequences p)) true
    ck "concatenated element values" (decide (disjoint_append_values p)) b

open CelCorpus in
private def checkProjectionEvidence (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m := fun (k : String) => Std.HashMap.ofList [(k, ((1 : Int64), true))]
  for table in [m "x", m "z", {}, (m "x").insert "z" (2, false)] do
    let p := (table, false)
    for test in [decide (evidence_key_first p), decide (evidence_key_last p),
                 decide (evidence_key_absent p), decide (evidence_key_present p),
                 decide (evidence_key_deep p), decide (evidence_key_null p)] do
      ck "key evidence and absorbed projection" test (!table.contains "z")
    for test in [decide (evidence_key_read p), decide (evidence_key_neg p),
                 decide (evidence_key_independent p), decide (evidence_key_null_neg p)] do
      ck "missing projection preserves failure" test table.isEmpty
  for ns in ([#[], #[-1], #[0], #[1], #[-1, 1]] : List (Array Int64)) do
    let p := (ns.map (·, false), false)
    for test in [decide (evidence_row_first p), decide (evidence_row_last p),
                 decide (evidence_row_read p), decide (evidence_row_neg p),
                 decide (evidence_row_absent p), decide (evidence_row_present p),
                 decide (evidence_row_deep p)] do
      ck "row differs from a string" test ns.isEmpty
    ck "row projection" (decide (evidence_row_independent p)) (ns.all (· >= 0))
    ck "unhinted row field" (decide (evidence_row_nonnull p)) true
    let deep := (ns.map (fun n => ((true, n), false)), false)
    ck "nested row projection" (decide (evidence_child_deep deep)) (ns.all (· >= 0))
  for value in [none, some false, some true] do
    let p := (#[((7 : Int64), value)], false)
    ck "absent optional projection" (decide (evidence_optional_null p)) value.isNone
    ck "present optional projection" (decide (evidence_optional_nonnull p)) value.isSome

open CelCorpus in
private def checkLiteralKeys (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let table := Std.HashMap.ofList [((1 : Int64), true), (2, true)]
  for matchKey in [(fun _ k => k == 1), (fun k _ => k == 1), (fun _ _ => true)] do
    ck "reject non-bijective key matching" (mapEqWith table table matchKey (· == ·)) false
  ck "unique counterparts" (mapEqWith table table (· == ·) (· == ·)) true
  let boundary := 9007199254740992
  let pairs : List (Int64 × UInt64) := [(1,1), (0,0), (2,2), (1,2), (2,1), (-1,1), (3,1),
    (-1,18446744073709551615), (9007199254740992,9007199254740993), (9007199254740993,9007199254740993),
    (Int64.maxValue,9223372036854775807), (Int64.minValue,9223372036854775808)]
  for p@(i,u) in pairs do
    let same := i.toInt == (u.toNat : Int)
    let both := (i == 1 && u == 2) || (i == 2 && u == 1)
    let one := i == 1 && u == 1
    let signed := LiteralKey.signed i.toInt
    let unsigned := LiteralKey.unsigned u.toNat
    ck "exact integer key" (signed == unsigned) same
    if same then ck "cross-domain key hash" (hash signed == hash unsigned) true
    ck "mixed map on left" (decide (literal_key_left p)) both
    ck "mixed map on right" (decide (literal_key_right p)) both
    ck "mixed map inequality" (decide (literal_key_ne p)) (!both)
    ck "last value on left" (decide (literal_key_single p)) one
    ck "last value on right" (decide (literal_key_single_rev p)) one
    for test in [decide (literal_key_size p), decide (literal_key_last p), decide (literal_key_latest p),
                 decide (mixed_kind p), decide (tagged_duplicate p), decide (tagged_duplicate_rev p)] do
      ck "one entry with the last key and value" test same
    ck "signed probe" (decide (literal_key_signed p)) (u == 1)
    ck "unsigned probe" (decide (literal_key_unsigned p)) (u == 1)
    ck "bound probe" (decide (literal_key_bound p)) true
    ck "exact double probe" (decide (literal_key_exact p)) (i.toInt == (boundary : Int) || u.toNat == boundary)
    ck "tagged addition" (decide (mixed_identical p)) one
    ck "tagged subtraction" (decide (mixed_zero p)) true
    ck "tagged product" (decide (mixed_product p)) ((i == 1 || i == -1) && u == 1)
    ck "tagged division" (decide (mixed_div p)) (i != 0 && u != 0)
    ck "tagged remainder" (decide (mixed_mod p)) (i != 0 && u != 0)
    ck "tagged index" (decide (mixed_index p)) one
    ck "unsigned key negation" (decide (mixed_negative p)) false

open CelCorpus in
private def checkKeyOverloads (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for s in ["", "x", "z", "é", "true", "1", "1.25", "1s", "1970-01-01T00:00:00Z"] do
    for b in [true, false] do
      let p := (s,b)
      for test in [decide (key_tag_strings p), decide (key_tag_lit p), decide (key_tag_null p),
                   decide (key_tag_empty p), decide (key_tag_string_use p),
                   decide (literal_key_list p), decide (literal_key_list_rev p),
                   decide (literal_key_value p), decide (literal_key_choice p)] do
        ck "wrapped text and Boolean keys" test true
      ck "dynamic Boolean conversion" (decide (key_tag_bools p)) (s == "true" || s == "1")
      ck "Boolean has no bytes conversion" (decide (key_tag_bytes p)) false
      ck "negated Boolean conversion failure" (decide (key_tag_bytes_neg p)) false
      ck "signed key conversion" (decide (key_tag_int p)) (s == "1")
      ck "unsigned key conversion" (decide (key_tag_uint p)) (s == "1")
      ck "double key conversion" (decide (key_tag_double p)) (s == "1.25")
      ck "timestamp key conversion" (decide (key_tag_stamp p)) (s == "1970-01-01T00:00:00Z")
      ck "duration key conversion" (decide (key_tag_span p)) (s == "1s")
      ck "key ordering" (decide (key_tag_order p)) (decide (s < "z"))
      ck "key size" (decide (key_tag_size p)) (s.length == 1)
      for test in [decide (key_tag_add p), decide (key_tag_eq p), decide (key_tag_in p),
                   decide (key_tag_sub p), decide (key_tag_affix p), decide (key_tag_arg p)] do
        ck "match a string key even if the other key fails" test (s == "x")
  for p in [("x","y"),("1","1"),("","x"),("true","true")] do
    for test in [decide (folded_signed p), decide (folded_unsigned p), decide (folded_double p)] do
      ck "parse both keys" test (p.1 == "1")
    ck "Boolean strings" (decide (folded_bool p)) (p.1 == "true" || p.1 == "1")
    ck "encode both keys" (decide (folded_bytes p)) (!p.1.isEmpty)
    ck "string identity" (decide (folded_string p)) true
    ck "key concatenation" (decide (folded_sum p)) (p.1.length == 1)
    ck "dynamic argument" (decide (folded_contains p)) p.1.isEmpty
    ck "empty string is not an empty collection" (decide (folded_empty p)) true

open CelCorpus in
private def checkTaggedScalars (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for test in [decide (tagged_all_nonnull 0), decide (tagged_all_null 0), decide (tagged_null_missing 0),
               decide (tagged_null_order 0), decide (tagged_null_order_neg 0)] do
    ck "null differs from a number and has no ordering" test false
  for test in [decide (tagged_has_null 0), decide (tagged_has_null_rev 0), decide (tagged_has_null_neg 0),
               decide (tagged_not_null 0), decide (tagged_one_null 0), decide (tagged_null_index 0),
               decide (tagged_null_member 0), decide (tagged_null_filter 0), decide (tagged_null_map 0),
               decide (tagged_empty 0), decide (tagged_null_order_mask 0)] do
    ck "preserve null in a heterogeneous sequence" test true
  for test in [decide (tagged_map_valid 0), decide (tagged_map_key 0), decide (tagged_map_uint 0),
               decide (tagged_map_mask 0)] do
    ck "valid tagged keys and error absorption" test true
  for test in [decide (tagged_map_null 0), decide (tagged_map_double 0), decide (tagged_map_double_neg 0),
               decide (tagged_map_bytes 0), decide (tagged_map_stamp 0), decide (tagged_map_span 0)] do
    ck "reject inadmissible key tags under null tests" test false
  for test in [decide (tagged_sum 0), decide (tagged_sub 0), decide (tagged_product 0),
               decide (tagged_div 0), decide (tagged_mod 0), decide (tagged_neg 0),
               decide (tagged_sum_span 0), decide (tagged_stamp_diff 0), decide (tagged_concat 0),
               decide (tagged_bytes 0), decide (tagged_text 0), decide (tagged_flags 0),
               decide (tagged_int 0), decide (tagged_uint 0), decide (tagged_double 0),
               decide (tagged_time 0), decide (tagged_span 0), decide (tagged_lookup 0)] do
    ck "dispatch on the stored scalar tag" test true
  ck "checked tagged overflow" (decide (tagged_checked 0)) false
  ck "tagged list search" (decide (tagged_key_list 0)) true
  ck "tagged list lookup" (decide (tagged_key_index 0)) true
  ck "invalid tagged UTF-8" (decide (tagged_text_bad 0)) false
  ck "fractional tagged index" (decide (tagged_lookup_bad 0)) false
  ck "signed and unsigned duplicates" (decide (tagged_repeat 0)) false

open CelCorpus in
private def checkMixedSiblings (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m := fun (k : String) => Std.HashMap.ofList [(k, (7 : Int32))]
  for table in [m "x", m "a", {}, (m "x").insert "a" 1] do
    let p := (table, false)
    for test in [decide (tagged_list_first p), decide (tagged_list_last p),
                 decide (tagged_rev_first p), decide (tagged_rev_last p),
                 decide (tagged_map_first p), decide (tagged_map_last p),
                 decide (tagged_map_rev_first p), decide (tagged_map_rev_last p),
                 decide (tagged_nested_first p), decide (tagged_nested_last p),
                 decide (tagged_opposite_first p), decide (tagged_opposite_last p),
                 decide (tagged_item_first p), decide (tagged_item_last p),
                 decide (tagged_value_first p), decide (tagged_value_last p)] do
      ck "independent literal domains in either clause order" test (!table.contains "a")
  for rows in ([#[], #[(0,true)], #[(1,false), (-1,true)]] : List (Array (Int64 × Bool))) do
    let p := (rows,false)
    for test in [decide (row_empty_seq_ne p), decide (row_empty_seq_ne_rev p),
                 decide (row_empty_map_ne p), decide (row_empty_map_ne_rev p)] do
      ck "product differs from both empty collections" test true
    for test in [decide (row_empty_seq_eq p), decide (row_empty_seq_eq_rev p),
                 decide (row_empty_map_eq p), decide (row_empty_map_eq_rev p)] do
      ck "product never equals an empty collection" test rows.isEmpty
    for test in [decide (row_nested_seq p), decide (row_nested_map p), decide (row_nested_value p)] do
      ck "nested empty collections differ from a product" test true
    ck "product list contains no empty map" (decide (row_nested_has p)) rows.isEmpty
  for maps in ([#[], #[{}], #[{}, .ofList [("a",1)]]] : List (Array (Std.HashMap String Int64))) do
    let p := (maps,false)
    for test in [decide (nested_empty_map p), decide (nested_empty_map_rev p),
                 decide (nested_empty_map_in p), decide (nested_empty_map_has p)] do
      ck "nested dynamic map emptiness" test (maps.all (·.isEmpty))
  for arrays in ([#[], #[#[]], #[#[], #[1]]] : List (Array (Array Int64))) do
    let p := (arrays,false)
    for test in [decide (nested_empty_seq p), decide (nested_empty_seq_rev p),
                 decide (nested_empty_seq_in p), decide (nested_empty_seq_has p)] do
      ck "nested dynamic sequence emptiness" test (arrays.all (·.isEmpty))
  for table in ([{}, .ofList [("a","x")]] : List (Std.HashMap String String)) do
    ck "empty sibling in a sequence" (decide (hinted_map_sibling (table,false))) true
    ck "empty sibling in a map" (decide (hinted_map_value (table,false))) true
  ck "missing optional scalar" (decide (option_empty none)) true
  ck "present optional scalar" (decide (option_empty (some 0))) true
  ck "absent array" (decide (option_array_empty none)) false
  ck "present empty array" (decide (option_array_empty (some #[]))) true
  ck "present nonempty array" (decide (option_array_empty (some #[1]))) false


open CelCorpus in
private def checkBatchInputs (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for m in ([{}, .ofList [("x",.empty)]] : List (Std.HashMap String ByteArray)) do
    for b in [true, false] do
      let p := (m,b)
      for test in [decide (key_map_left p), decide (key_map_right p),
                   decide (key_map_sibling p), decide (key_map_sibling_rev p),
                   decide (key_map_value p), decide (key_map_nested p), decide (key_map_dyn_empty p)] do
        ck "single entry with a dynamic key" test true
      ck "populated branch first" (decide (key_map_if p)) (m.isEmpty || b)
      ck "empty branch first" (decide (key_map_else p)) (m.isEmpty || !b)
      ck "filtered empty map" (decide (key_map_filtered p)) m.isEmpty
  ck "explicit null" (decide (input_null .null)) true
  ck "tagged null" (decide (input_scalar_null .null)) true
  ck "tagged text" (decide (input_scalar_null (.text ""))) false
  ck "admissible tagged key" (decide (input_scalar_key (.flag false))) true
  ck "invalid tagged key" (decide (input_scalar_key (.bytes .empty))) false
  ck "key text" (decide (input_key_text (.text "x"))) true
  ck "key sum" (decide (input_key_sum (.unsigned 1))) true
  ck "tagged list with null" (decide (input_scalar_list [.text "x", .null])) true
  ck "tagged list without null" (decide (input_scalar_list [.flag false])) false
  for m in ([{}, .ofList [(.unsigned 0,1)], .ofList [(.text "0",1)]] :
      List (Std.HashMap LiteralKey Int64)) do
    ck "explicit literal keys" (decide (input_key_map m)) (!m.isEmpty)
    ck "explicit integer lookup" (decide (input_key_map_get m)) (m.contains (.signed 0))
    ck "explicit key iteration" (decide (input_key_map_all m)) true
  for pair in [("x",true), ("y",true), ("x",false)] do
    ck "unhinted list" (decide (field_tags_list pair)) (pair == ("x",true))
    ck "unhinted map" (decide (field_tags_map pair)) (pair == ("x",true))
  for n in [0, 1] do
    ck "unhinted products" (decide (field_tags_product ((0,false),(n,false)))) (n == 0)

open CelCorpus in
private def checkWrappedNulls (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let zero := Scalar.number (.signed 0)
  for (x,absent) in [(none,true), (some .null,true), (some zero,false), (some (.flag false),false)] do
    ck "option scalar is null" (decide (wrapped_null x)) absent
    ck "option scalar is present" (decide (wrapped_live x)) (!absent)
    ck "negated option null test" (decide (wrapped_neg x)) absent
    ck "option scalar reversed" (decide (wrapped_rev x)) absent
    let m := Std.HashMap.ofList [("x",x)]
    ck "map entry null" (decide (entry_null m)) absent
    ck "map entry live" (decide (entry_live m)) (!absent)
  ck "missing entry has no null value" (decide (entry_null {})) false
  ck "missing entry has no non-null value" (decide (entry_live {})) false
  for (x,absent) in [(none,true), (some none,true), (some (some .null),true), (some (some zero),false)] do
    ck "nested option null" (decide (inner_null x)) absent
    ck "nested presence" (decide (inner_live x)) (!absent)
    ck "nested dyn null" (decide (inner_neg x)) absent
  ck "wrapped absence" (decide (inner_none (some none))) true
  ck "wrapped null carrier" (decide (wrapped_nullvalue (some .null))) true
  for (xs,allLive) in [(#[],true), (#[some zero],true), (#[some zero,none],false),
                         (#[some zero,some .null],false)] do
    ck "all live" (decide (items_live xs)) allLive
    ck "exists null" (decide (items_null xs)) (!allLive)
    ck "list all live" (decide (list_live xs.toList)) allLive
  ck "indexed wrapped null" (decide (item_null #[some .null])) true
  ck "missing item" (decide (item_null #[])) false
  ck "negated missing item" (decide (item_neg #[])) false
  ck "negated live item" (decide (item_neg #[some zero])) true

open CelCorpus in
private def checkUnhintedWidths (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Binary32 cannot represent 2^24 + 1 or 4097^2. Both are exact in binary64.
  let p : Float32 × Float32 := (16777216,1)
  ck "float sum avoids early rounding" (decide (unhinted_float_sum p)) false
  ck "float exact sum" (decide (unhinted_float_exact p)) true
  ck "float difference" (decide (unhinted_float_sub (p.1,-1))) true
  ck "float product" (decide (unhinted_float_mul (4097,4097))) true
  ck "float quotient" (decide (unhinted_float_div (1,3))) true
  ck "float comparisons" (decide (unhinted_float_cmp p)) true
  ck "float literal operand" (decide (unhinted_float_literal p)) true
  let hi := Int32.maxValue
  let lo := Int32.minValue
  ck "signed sum" (decide (unhinted_int_sum (hi,1))) true
  ck "unwrapped signed sum" (decide (unhinted_int_add (hi,1))) true
  ck "signed subtraction" (decide (unhinted_int_sub (lo,1))) true
  ck "signed multiplication" (decide (unhinted_int_mul (65536,65536))) true
  ck "signed division" (decide (unhinted_int_div (lo,-1))) true
  ck "signed remainder" (decide (unhinted_int_mod (lo,-1))) true
  ck "undefined signed remainder" (decide (unhinted_int_mod_neg (lo,0))) false
  ck "signed negation" (decide (unhinted_int_neg (lo,0))) true
  ck "signed literal on either side" (decide (unhinted_int_literal (hi,0))) true
  ck "signed comparisons" (decide (unhinted_int_cmp (hi,lo))) true
  ck "overflow after widening" (decide (unhinted_int_over64 (1,0))) false
  ck "overflow under negation" (decide (unhinted_int_error (1,0))) false
  let max : UInt32 := 0xffffffff
  ck "unsigned sum" (decide (unhinted_uint_sum (max,1))) true
  ck "unwrapped unsigned sum" (decide (unhinted_uint_add (max,1))) true
  ck "unsigned subtraction" (decide (unhinted_uint_sub (max,1))) true
  ck "unsigned multiplication" (decide (unhinted_uint_mul (65536,65536))) true
  ck "unsigned division" (decide (unhinted_uint_div (max,1))) true
  ck "unsigned remainder" (decide (unhinted_uint_mod (max,2))) true
  ck "unsigned underflow" (decide (unhinted_uint_underflow (0,1))) false
  ck "unsigned negation" (decide (unhinted_uint_neg (1,0))) false
  ck "unsigned comparisons" (decide (unhinted_uint_cmp (max,1))) true

open CelCorpus in
private def checkUnhintedProbes (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m : Std.HashMap Int64 Int64 := .ofList [(1,1)]
  for k in [LiteralKey.unsigned 1, .signed 1, .unsigned 0, .flag true, .text "1"] do
    let hit := k == .signed 1
    let p := (k,false)
    let q := (k,m)
    for result in [decide (literal_probe_in p), decide (literal_probe_raw p),
                   decide (literal_probe_find p), decide (literal_probe_at p),
                   decide (literal_stored_in q), decide (literal_stored_raw q),
                   decide (literal_stored_find q), decide (literal_stored_at q)] do
      ck "unhinted LiteralKey probe" result hit
  for (k,hit) in [(Scalar.number (.unsigned 1),true), (.number (.signed 1),true),
                  (.number (Numeric.ofFloat 1),true), (.number (Numeric.ofFloat 1.5),false),
                  (.text "1",false), (.null,false), (.bytes .empty,false)] do
    let p := (k,false)
    let q := (k,m)
    for result in [decide (scalar_probe_in p), decide (scalar_probe_raw p),
                   decide (scalar_probe_find p), decide (scalar_probe_at p),
                   decide (scalar_stored_in q), decide (scalar_stored_raw q),
                   decide (scalar_stored_find q), decide (scalar_stored_at q),
                   decide (tag_in_array (k,#[1])), decide (tag_at_array (k,#[2,1]))] do
      ck "unhinted scalar probe" result hit
    ck "absorb missing key" (decide (scalar_absorb q)) true
    ck "negate missing key" (decide (scalar_lookup_not q)) false
    ck "negate membership" (decide (scalar_probe_absent q)) (!hit)
  ck "negate a defined unequal entry"
    (decide (scalar_lookup_not (.number (.unsigned 1),.ofList [(1,2)]))) true
  for k in [0,1,(0xffffffffffffffff : UInt64)] do
    let p := (k,false)
    let q := (k,m)
    for result in [decide (unsigned_probe_in p), decide (unsigned_probe_raw p),
                   decide (unsigned_probe_find p), decide (unsigned_probe_at p),
                   decide (unsigned_stored_in q), decide (unsigned_stored_raw q),
                   decide (unsigned_stored_find q), decide (unsigned_stored_at q)] do
      ck "unhinted unsigned probe" result (k == 1)
  let narrow : Std.HashMap UInt32 Int64 := .ofList [(1,1)]
  for k in [LiteralKey.signed 1, .unsigned 4294967297, .signed (-4294967295)] do
    ck "narrow membership" (decide (bounded_unsigned_in (k,narrow))) (k == .signed 1)
    ck "narrow lookup" (decide (bounded_unsigned_at (k,narrow))) (k == .signed 1)

open CelCorpus in
private def checkProbeDomains (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Membership can return a defined miss. Indexing requires a hit.
  -- An invalid insertion is an error even under negation.
  let check := fun label miss masked read build neg => do
    ck (label ++ " membership miss") miss true
    ck (label ++ " absorbed miss") masked true
    ck (label ++ " index miss") read false
    ck (label ++ " invalid key") build false
    ck (label ++ " negated invalid key") neg false
  let bytes := "x".toUTF8
  check "bytes" (decide (miss_bytes bytes)) (decide (absorb_bytes bytes))
    (decide (read_bytes bytes)) (decide (build_bytes bytes)) (decide (build_not_bytes bytes))
  check "double" (decide (miss_double 1.0)) (decide (absorb_double 1.0))
    (decide (read_double 1.0)) (decide (build_double 1.0)) (decide (build_not_double 1.0))
  check "list" (decide (miss_list #[1])) (decide (absorb_list #[1]))
    (decide (read_list #[1])) (decide (build_list #[1])) (decide (build_not_list #[1]))
  let table : Std.HashMap String Int64 := .ofList [("x",1)]
  check "map" (decide (miss_map table)) (decide (absorb_map table))
    (decide (read_map table)) (decide (build_map table)) (decide (build_not_map table))
  check "null" (decide (miss_null .null)) (decide (absorb_null .null))
    (decide (read_null .null)) (decide (build_null .null)) (decide (build_not_null .null))
  check "instant" (decide (miss_instant {})) (decide (absorb_instant {}))
    (decide (read_instant {})) (decide (build_instant {})) (decide (build_not_instant {}))
  check "span" (decide (miss_span {})) (decide (absorb_span {}))
    (decide (read_span {})) (decide (build_span {})) (decide (build_not_span {}))
  check "prod" (decide (miss_prod (1,false))) (decide (absorb_prod (1,false)))
    (decide (read_prod (1,false))) (decide (build_prod (1,false))) (decide (build_not_prod (1,false)))
  ck "dynamic map" (decide (miss_bytes_reverse .empty)) true
  ck "negated dynamic lookup" (decide (read_bytes_reverse .empty)) false
  ck "empty map" (decide (miss_empty .empty)) true
  ck "empty map lookup" (decide (failed_empty .empty)) true
  ck "byte key construction" (decide (build_bytes_dyn .empty)) false
  for n in [1.0,1.5] do
    ck "exact double membership" (decide (hit_double n)) (n == 1)
    ck "exact double lookup" (decide (read_number n)) (n == 1)
    ck "double key construction" (decide (build_double_dyn n)) false

open CelCorpus in
private def checkNullableEquality (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let values : List (Option (Option Int64)) := [none, some none, some (some 0), some (some 1)]
  for a in values do
    for b in values do
      let same := a.join == b.join
      let xs := #[a,b]
      for answer in [decide (nullable_eq xs), decide (nullable_reverse xs), decide (nullable_dyn xs),
          decide (nullable_list xs), decide (nullable_map xs), decide (nullable_nested xs),
          decide (nullable_member xs), decide (nullable_contains xs), decide (nullable_raw (a,b)),
          decide (nullable_raw_list (a,b)), decide (nullable_raw_map (a,b))] do
        ck "optional equality" answer same
      for answer in [decide (nullable_ne xs), decide (nullable_reverse_ne xs), decide (nullable_neg xs),
          decide (nullable_lists_ne xs), decide (nullable_maps_ne xs), decide (nullable_unique xs),
          decide (nullable_raw_rev (a,b))] do
        ck "optional inequality" answer (!same)
      ck "two nulls cannot differ" (decide (nullable_consistent xs)) false
  ck "out of bounds equality" (decide (nullable_eq #[none])) false
  ck "out of bounds inequality" (decide (nullable_ne #[none])) false
  ck "out of bounds masked" (decide (nullable_missing #[none])) true

open CelCorpus in
private def checkOptionalArithmetic (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let lo := some Int32.minValue
  let hi := some Int32.maxValue
  ck "optional negate" (decide (wrapped_neg_min (lo,false))) true
  ck "optional negate without dyn" (decide (wrapped_neg_plain (lo,false))) true
  ck "nested optional negate" (decide (wrapped_inner_neg (some lo,false))) true
  ck "nested optional compare" (decide (wrapped_inner_pos (some lo,false))) true
  ck "negate direct input" (decide (wrapped_direct_neg lo)) true
  ck "negate direct input without dyn" (decide (wrapped_direct_plain lo)) true
  ck "optional addition" (decide (wrapped_sum (hi,false))) true
  ck "optional division" (decide (wrapped_div (lo,false))) true
  ck "optional negation in array" (decide (wrapped_array_neg #[some lo])) true
  ck "optional ordering" (decide (wrapped_array_cmp #[some lo])) true
  for absent in [none, some none] do
    ck "negation requires a value" (decide (wrapped_array_neg #[absent])) false
    ck "ordering requires a value" (decide (wrapped_array_cmp #[absent])) false
  ck "mask absent operand" (decide (wrapped_neg_absorb (none,false))) true
  ck "absent operand under negation" (decide (wrapped_neg_error (none,false))) false
  ck "absent operand under null test" (decide (wrapped_neg_null none)) false
  ck "present operand under null test" (decide (wrapped_neg_null lo)) true
  let u : Option UInt32 := some 0xffffffff
  ck "optional unsigned sum" (decide (wrapped_wide_uint (u,false))) true
  ck "optional reversed unsigned sum" (decide (wrapped_uint_plain (u,false))) true
  ck "optional unsigned negation" (decide (wrapped_uint_invalid (u,false))) false
  let p : Option Float32 × Option Float32 := (some 16777216, some 1)
  ck "optional addition avoids rounding" (decide (wrapped_rounded p)) false
  ck "optional addition at binary64" (decide (wrapped_exact p)) true
  ck "optional order after addition" (decide (wrapped_f32_cmp p)) true
  ck "optional float multiplication" (decide (wrapped_f32_product (some 4097,some 4097))) true
  ck "missing float operand" (decide (wrapped_exact (some 16777216,none))) false

open CelCorpus in
private def checkReceiverFields (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m : Std.HashMap String Int32 := .ofList [("x",1)]
  let p := (#[m],false)
  ck "map has x" (decide (map_field_missing p)) false
  ck "map selects x" (decide (map_field_read p)) true
  ck "map lacks y" (decide (map_field_other p)) true
  ck "empty array" (decide (map_field_read (#[],false))) true
  ck "empty map" (decide (map_field_missing (#[{}],false))) true
  ck "missing key" (decide (map_field_lookup (#[{}],false))) false
  ck "missing key under negation" (decide (map_field_neg (#[{}],false))) false
  ck "missing key masked" (decide (map_field_mask (#[{}],false))) true
  let names : Std.HashMap String Int32 := .ofList [("encode",1),("encode_",0),("end",1),("inner",1)]
  ck "map key retains CEL name" (decide (map_field_encode (#[names],false))) true
  ck "keyword map key" (decide (map_field_keyword (#[names],false))) true
  ck "map implementation field name" (decide (map_field_inner (#[names],false))) true
  ck "map hides implementation field" (decide (map_field_inner p)) false
  let mixed : Std.HashMap LiteralKey Int32 := .ofList [(.text "x",1),(.text "encode",1),(.signed 1,2)]
  let q := (#[mixed],false)
  ck "tagged map has x" (decide (mixed_field_missing q)) false
  ck "tagged map reads x" (decide (mixed_field_read q)) true
  ck "tagged map lacks y" (decide (mixed_field_other q)) true
  ck "tagged map uses original spelling" (decide (mixed_field_encode q)) true
  let nums : Std.HashMap Int64 Int32 := .ofList [(1,1)]
  let r := (#[nums],false)
  ck "integer key absent" (decide (integer_field_absent r)) true
  ck "integer key read" (decide (integer_field_read r)) false
  ck "integer key negation" (decide (integer_field_neg r)) false
  ck "integer key masked" (decide (integer_field_mask r)) true
  ck "known integer keys" (decide (typed_key_missing #[nums])) true
  let other : Std.HashMap Nat Int32 := .ofList [(1,1)]
  ck "non-CEL key hides map internals" (cel_has% other inner) false
  ck "non-CEL key preserves value type" ((cel_field% other inner (Bool)) == (none : Option Int32)) true
  for x in [some m, none] do
    let xs := (#[x],false)
    ck "optional map" (decide (some_map_read xs)) x.isSome
    ck "optional map absent" (decide (some_map_missing xs)) x.isNone
    ck "optional map negated" (decide (some_map_neg xs)) false
    ck "optional map masked" (decide (some_map_mask xs)) true
  for x in [some ((1 : Int64),true), none] do
    let xs := (#[x],false)
    ck "optional row" (decide (some_row_read xs)) x.isSome
    ck "optional row absent" (decide (some_row_missing xs)) x.isNone
    ck "optional row flag" (decide (some_row_flag xs)) x.isSome
    ck "optional row negated" (decide (some_row_neg xs)) false
    ck "typed optional row" (decide (typed_row_field #[x])) x.isSome
  let nested : Std.HashMap String (Std.HashMap String Int32) := .ofList [("a",.ofList [("b",1)])]
  ck "chained map" (decide (chained_map_read (#[nested],false))) true
  ck "missing final key" (decide (chained_map_missing (#[.ofList [("a",m)]],false))) true
  ck "missing intermediate key" (decide (chained_map_missing (#[{}],false))) false
  ck "missing intermediate masked" (decide (chained_map_mask (#[{}],false))) true
  let inner := mixed.insert (.text "b") 1
  ck "chained optional map" (decide (chained_opt_read (#[some (some (.ofList [("a",some inner)]))],false))) true
  ck "chained absent receiver" (decide (chained_opt_mask (#[none,some none],false))) true
  ck "present key with null value" (decide (nested_key_null #[.ofList [("x",none)]])) true
  let helpers : Array (Option CelTest.MaybeHelpers) := #[some (some {encode_ := 1})]
  ck "alias preserves generated field" (decide (alias_field_read helpers)) true
  ck "alias preserves generated presence" (decide (alias_field_missing helpers)) false
  ck "aliased absence" (decide (alias_field_missing #[none,some none,some (some {})])) true

open CelCorpus in
private def checkProductEquality (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let nan := Float.ofBits 0x7ff8000000000001
  for f in [1.0,0.0,-0.0,nan] do
    let x := (f,true)
    for answer in [decide (pair_eq x), decide (pair_eq_rev x), decide (pair_plain x),
        decide (pair_list x)] do
      ck "product equality" answer (!f.isNaN)
    for answer in [decide (pair_ne x), decide (pair_ne_rev x), decide (pair_map x)] do
      ck "product inequality" answer f.isNaN
    let y := (f.toFloat32,true)
    ck "binary32 product" (decide (pair32_eq y)) (!f.isNaN)
    ck "binary32 product reversed" (decide (pair32_ne y)) f.isNaN
    ck "binary32 product without dyn" (decide (pair32_plain y)) (!f.isNaN)
  for (a,b,same) in [((0.0,true),(-0.0,true),true), ((1.0,true),(1.0,false),false),
          ((nan,true),(nan,true),false), ((1.0,true),(2.0,true),false)] do
    let xs := #[a,b]
    ck "indexed product" (decide (pair_elems xs)) same
    ck "indexed product reversed" (decide (pair_elems_ne xs)) (!same)
    ck "list of products" (decide (pair_elems_list xs)) same
    ck "map of products" (decide (pair_elems_map xs)) same
  let xs : Array (Option (Option Int64) × Bool) := #[(none,true), (some none,true)]
  ck "optional product" (decide (pair_opts xs)) true
  ck "optional product inequality" (decide (pair_opts_ne xs)) false
  ck "optional product without dyn" (decide (pair_opts_plain xs)) true
  ck "direct optional product" (decide (pair_opt_self (some none,true))) true

open CelCorpus in
private def checkOptionalMaps (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m : Std.HashMap String Int32 := .ofList [("x", 1)]
  for x in [some m, some {}, none] do
    let hit := x.any (·.contains "x")
    ck "optional map presence" (decide (om_has x)) hit
    ck "optional map membership" (decide (om_in x)) hit
    ck "negated membership" (decide (om_not_in x)) (x.any (·.isEmpty))
    ck "optional map index" (decide (om_read x)) hit
    ck "optional map selection" (decide (om_dot x)) hit
    ck "optional map size" (decide (om_size x)) hit
    ck "optional map all" (decide (om_all x)) x.isSome
    ck "optional map exists" (decide (om_exists x)) hit
    ck "optional map exists_one" (decide (om_one x)) hit
    ck "optional map filter" (decide (om_filter x)) hit
    ck "optional map transform" (decide (om_transform x)) hit
    ck "optional map filter and lookup" (decide (om_pick x)) hit
    ck "map has no contains method" (decide (om_bad_method x)) false
    ck "map lookup error absorbed" (decide (om_mask x)) true
    ck "absent size under negation" (decide (om_fail x)) hit
    ck "map receiver under null test" (decide (om_live x)) x.isSome
    ck "optional map without dyn" (decide (om_plain x)) hit
  for x in [some (some m), some none, none] do
    ck "nested map operations" (decide (om_nested x)) x.join.isSome
    ck "nested map iteration" (decide (om_nested_keys x)) x.join.isSome
    ck "nested map error absorbed" (decide (om_nested_mask x)) true

open CelCorpus in
private def checkOptionalSequences (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let xs : Array Int64 := #[1, 2]
  for x in [some xs, some #[], none] do
    let pair := x.any (·.size == 2)
    ck "optional array membership" (decide (oa_in x)) pair
    ck "optional array index" (decide (oa_lookup x)) pair
    ck "optional array size" (decide (oa_size x)) pair
    ck "optional array all" (decide (oa_all x)) x.isSome
    ck "optional array exists" (decide (oa_exists x)) pair
    ck "optional array exists_one" (decide (oa_one x)) pair
    ck "optional array filter" (decide (oa_filter x)) pair
    ck "optional array map" (decide (oa_map x)) pair
    ck "optional array filtered map" (decide (oa_pick x)) pair
    ck "optional array unique" (decide (oa_unique x)) x.isSome
    ck "optional array contains" (decide (oa_contains x)) pair
    ck "optional array append" (decide (oa_append x)) pair
    ck "optional array prepend" (decide (oa_prepend x)) pair
    ck "optional array plus itself" (decide (oa_both x)) pair
    ck "empty append under null test" (decide (oa_empty x)) x.isSome
    ck "optional contains under negation" (decide (oa_not x)) (x.any (·.isEmpty))
    ck "array lookup error absorbed" (decide (oa_mask x)) true
    ck "optional array without dyn" (decide (oa_plain x)) pair
  ck "optional duplicates" (decide (oa_unique (some #[1, 1]))) false
  ck "optional multiple matches" (decide (oa_one (some #[1, 1]))) false
  for x in [some (some xs), some none, none] do
    let hit := x.join.isSome
    ck "nested array operations" (decide (oa_nested x)) hit
    ck "nested array quantifiers" (decide (oa_nested_each x)) hit
    ck "nested array transformations" (decide (oa_nested_seq x)) hit
    ck "nested array addition" (decide (oa_nested_concat x)) hit
    ck "nested array methods" (decide (oa_nested_methods x)) hit
  for x in [some [1, 2], none] do
    ck "optional list operations" (decide (oa_list x)) x.isSome
    ck "optional list methods" (decide (oa_list_methods x)) x.isSome
    ck "optional list addition" (decide (oa_list_concat x)) x.isSome
    ck "optional list transformation" (decide (oa_list_map x)) x.isSome
  for x in [some #[CelTest.Tier.BASIC], none] do
    ck "optional enum methods" (decide (oa_enum x)) x.isSome
    ck "optional enum iteration" (decide (oa_enum_each x)) x.isSome
    ck "optional enum lookup" (decide (oa_enum_read x)) x.isSome
  ck "optional enum discrepancy" (decide (oa_enum_read (some #[.PREMIUM]))) false

open CelCorpus in
private def checkOptionalScalars (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for x in [some "12", some "z", none] do
    let hit := x == some "12"
    ck "optional prefix" (decide (os_starts x)) hit
    ck "optional suffix" (decide (os_ends x)) hit
    ck "optional pattern" (decide (os_matches x)) hit
    ck "optional substring" (decide (os_contains x)) hit
    ck "optional string size" (decide (os_size x)) hit
    ck "optional left operand" (decide (os_order x)) hit
    ck "optional right operand" (decide (os_order_rev x)) hit
    ck "optional string" (decide (os_str x)) hit
    ck "optional signed" (decide (os_int x)) hit
    ck "optional unsigned" (decide (os_uint x)) hit
    ck "optional double" (decide (os_double x)) hit
    ck "optional bytes" (decide (os_bytes x)) hit
    ck "absent prefix under negation" (decide (os_fail x)) (x == some "z")
    ck "pattern error absorbed" (decide (os_mask x)) true
  for present in [true, false] do
    ck "optional bool" (decide (os_bool (if present then some "true" else none))) present
    ck "optional timestamp parse" (decide (os_time (if present then some "1970-01-01T00:00:00Z" else none))) present
    ck "optional duration parse" (decide (os_span (if present then some "1s" else none))) present
    ck "optional int to string" (decide (os_number (if present then some 12 else none))) present
    ck "optional instant" (decide (os_instant (if present then some {} else none))) present
    ck "optional duration" (decide (os_duration (if present then some {seconds := 1} else none))) present
    let bytes := if present then some "ab".toUTF8 else none
    ck "optional bytes methods" (decide (os_bytes_raw bytes)) present
    ck "optional UTF-8" (decide (os_utf8 bytes)) present
  for x in [some (some "12"), some none, none] do
    ck "nested optional conversion" (decide (os_nested x)) x.join.isSome
    ck "nested optional size negated" (decide (os_nested_miss x)) x.join.isSome

open CelCorpus in
private def checkBatchFields (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let m : Std.HashMap String Int32 := .ofList [("x", 1)]
  for t in [m, {}] do
    let p := (t, false)
    let pp := (p, true)
    let hit := t.contains "x"
    ck "intermediate product presence" (decide (mid_has p)) hit
    ck "intermediate product lookup" (decide (mid_read p)) hit
    ck "product lookup without dyn" (decide (mid_plain p)) hit
    ck "product missing key" (decide (mid_other p)) true
    ck "product missing key masked" (decide (mid_mask p)) true
    ck "nested product presence" (decide (mid_deep_has pp)) hit
    ck "nested product lookup" (decide (mid_deep_read pp)) hit
    ck "nested product without dyn" (decide (mid_deep_plain pp)) hit
    ck "dynamic intermediate product" (decide (mid_deep_dynamic pp)) hit
  for x in [some m, some {}, none] do
    let p := (x, true)
    ck "product optional field" (decide (mid_optional p)) (x.any (·.contains "x"))
    ck "product optional presence" (decide (mid_optional_missing p)) (!(x.any (·.contains "x")))
    ck "product optional error masked" (decide (mid_optional_mask p)) true
  let row : CelTest.MaybeHelpers := some {encode_ := 1}
  for x in [row, none] do
    ck "aliased null" (decide (alias_null x)) x.isNone
    ck "aliased value" (decide (alias_present x)) x.isSome
    ck "aliased null without dyn" (decide (alias_plain_null x)) x.isNone
    ck "aliased value without dyn" (decide (alias_plain_present x)) x.isSome
    ck "negated alias" (decide (alias_neg x)) x.isNone
    ck "null on left" (decide (alias_left x)) x.isNone
    ck "alias equality" (decide (alias_equal x)) true
    ck "alias inequality" (decide (alias_unequal x)) false
    ck "alias selection" (decide (alias_value x)) x.isSome
    ck "alias plain selection" (decide (alias_plain_field x)) x.isSome
    ck "alias all" (decide (alias_all #[row, x])) x.isSome
    ck "alias exists" (decide (alias_any #[x, row])) x.isNone
    ck "alias pair" (decide (alias_pair #[x, row])) x.isSome
  ck "distinct present records" (decide (alias_pair #[some {}, row])) false
  for xs in [#[], #[1]] do
    ck "array representation" (decide (internal_array xs)) false
    ck "array representation read" (decide (internal_read xs)) false
    ck "array representation negated" (decide (internal_neg xs)) false
    ck "array representation masked" (decide (internal_mask xs)) true
    ck "array alias" (decide (internal_alias xs)) false
    ck "list representation" (decide (internal_list xs.toList)) false
    ck "nested optional array" (decide (internal_nested (some (some xs)))) false
  ck "byte representation" (decide (internal_bytes "ab".toUTF8)) false
  ck "string representation" (decide (internal_string "ab")) false
  ck "timestamp representation" (decide (internal_time {})) false
  ck "duration representation" (decide (internal_duration {})) false
  ck "integer representation" (decide (internal_int 1)) false
  ck "unsigned representation" (decide (internal_uint 1)) false
  ck "float representation" (decide (internal_float 1)) false
  ck "float32 representation" (decide (internal_single 1)) false
  ck "Boolean representation" (decide (internal_bool true)) false
  ck "null representation" (decide (internal_null .null)) false
  ck "scalar representation" (decide (internal_scalar (.text "x"))) false
  ck "key representation" (decide (internal_key (.text "x"))) false
  ck "universe lift" (decide (internal_lift ⟨1⟩)) false
  ck "enum representation" (decide (internal_enum .BASIC)) false

-- Null equality is independent of the payload's comparator, even when
-- scalar and Option instances could also apply.
example [IsNull α] (v : α) : CelEq.equal (.null : NullValue) v = IsNull.test v := rfl
example [IsNull α] (v : α) : CelEq.equal v (.null : NullValue) = IsNull.test v := rfl
example : CelEq.equal (.null : NullValue) (.null : NullValue) = true := rfl
example (v : Scalar) : CelEq.equal (.null : NullValue) v = IsNull.test v := by
  cases v <;> first | rfl | simp only [CelEq.equal, CelEq.equal?, guard] <;> split <;> rfl
example (v : Option Scalar) : CelEq.equal v (.null : NullValue) = IsNull.test v := by
  cases v with
  | none => rfl
  | some s => cases s <;> first | rfl | simp only [CelEq.equal, CelEq.equal?, guard] <;> split <;> rfl

open CelCorpus in
private def checkNullElements (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let row : CelTest.MaybeHelpers := some {}
  for xs in [#[], #[none], #[row], #[row, none], #[none, none]] do
    let hit := xs.any Option.isNone
    let single := xs.size == 1 && hit
    ck "alias membership" (decide (alias_in xs)) hit
    ck "alias nonmembership" (decide (alias_not_in xs)) (!hit)
    ck "alias contains" (decide (alias_contains xs)) hit
    ck "alias not contains" (decide (alias_not_contains xs)) (!hit)
    ck "alias contains null" (decide (alias_contains_null xs)) hit
    ck "alias not contains null" (decide (alias_not_contains_null xs)) (!hit)
    ck "alias dyn contains" (decide (alias_dyn_contains xs)) hit
    ck "alias dyn not contains" (decide (alias_dyn_not_contains xs)) (!hit)
    ck "alias list contains" (decide (alias_list_contains xs.toList)) hit
    ck "alias list not contains" (decide (alias_list_not_contains xs.toList)) (!hit)
    ck "alias list membership" (decide (alias_list xs.toList)) hit
    ck "alias array right null" (decide (alias_single xs)) single
    ck "alias array left null" (decide (alias_single_rev xs)) single
    ck "alias array inequality" (decide (alias_different xs)) (!single)
    ck "alias array reverse inequality" (decide (alias_different_rev xs)) (!single)
  for pairs in [[], [("a", none)], [("a", row)], [("b", none)], [("a", none), ("b", row)]] do
    let m := Std.HashMap.ofList pairs
    let single := m.size == 1 && m["a"]?.any Option.isNone
    ck "alias map right null" (decide (alias_map m)) single
    ck "alias map left null" (decide (alias_map_rev m)) single
    ck "alias map inequality" (decide (alias_map_ne m)) (!single)
  for xs in [#[], #[none], #[some none], #[some row], #[some row, some none]] do
    let hit := xs.any fun x => x.join.isNone
    let single := xs.size == 1 && hit
    ck "nested alias membership" (decide (alias_nested_in xs)) hit
    ck "nested alias nonmembership" (decide (alias_nested_not_in xs)) (!hit)
    ck "alias nested contains" (decide (alias_nested_contains xs)) hit
    ck "alias nested not contains" (decide (alias_nested_not_contains xs)) (!hit)
    ck "alias nested contains null" (decide (alias_nested_contains_null xs)) hit
    ck "alias nested not contains null" (decide (alias_nested_not_contains_null xs)) (!hit)
    ck "alias nested dyn contains" (decide (alias_nested_dyn_contains xs)) hit
    ck "alias nested dyn not contains" (decide (alias_nested_dyn_not_contains xs)) (!hit)
    ck "nested alias right null" (decide (alias_nested_single xs)) single
    ck "nested alias left null" (decide (alias_nested_rev xs)) single
    ck "nested alias inequality" (decide (alias_nested_ne xs)) (!single)
  -- Line has neither BEq nor CelEq.
  for v in [none, some (⟨1, true⟩ : CelTest.Line)] do
    ck "record right null" (decide (record_null #[v])) v.isNone
    ck "record left null" (decide (record_null_rev #[v])) v.isNone
    ck "record null membership" (decide (record_null_in #[v])) v.isNone
    ck "record null contains" (decide (record_contains #[v])) v.isNone

open CelCorpus in
private def checkHintedPresence (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for p in [((0 : Int64), false), (1, true)] do
    ck "required product fst" (decide (hint_fst p)) true
    ck "required product snd" (decide (hint_snd p)) true
    ck "accessor before projection" (decide (hint_accessor {encode_ := p.1})) (p.1 != 0)
  for v in [none, some (0 : Int64), some 1] do
    ck "hinted optional product" (decide (hint_optional (v, false))) v.isSome
    ck "hint optional null" (decide (hint_optional_null (v, false))) v.isNone
    ck "hint optional value" (decide (hint_optional_value (v, false))) v.isSome
    ck "hint optional not value" (decide (hint_optional_not_value (v, false))) v.isNone
    ck "hint optional rev" (decide (hint_optional_rev (v, false))) v.isNone
    ck "hint optional dyn" (decide (hint_optional_dyn (v, false))) v.isSome
    let p := (v, false)
    ck "hint list null" (decide (hint_list_null p)) v.isNone
    ck "hint map null" (decide (hint_map_null p)) v.isNone
    ck "hint dot null" (decide (hint_dot_null p)) v.isNone
    ck "hint list iterator" (decide (hint_all_value p)) v.isSome
    ck "hint transform" (decide (hint_mapped_null p)) v.isNone
    ck "hint filter" (decide (hint_filter_null p)) v.isNone
    ck "hint nested iterator" (decide (hint_nested_null p)) v.isNone
    ck "hint map key" (decide (hint_key p)) v.isSome
    ck "hint indexed key" (decide (hint_index_key p)) v.isSome
    ck "hint iterator key" (decide (hint_iter_key p)) v.isSome
    ck "negating a key error" (decide (hint_bad_key_negated p)) false
    ck "absorbing a key error" (decide (hint_key_absorbed p)) true
    ck "optional before literal" (decide (hint_mixed_left p)) v.isNone
    ck "optional after literal" (decide (hint_mixed_right p)) v.isNone
    ck "mixed map values" (decide (hint_mixed_map p)) v.isNone
    ck "key from mixed list" (decide (hint_mixed_key p)) v.isSome
    ck "optional branch" (decide (hint_branch_null p)) v.isNone
    ck "literal branch" (decide (hint_branch_null (v, true))) false
    ck "optional append" (decide (hint_append_null p)) v.isNone
    ck "key from transform" (decide (hint_computed_key p)) v.isSome
    ck "empty sibling" (decide (hint_nested_empty p)) v.isNone
    ck "optional beside empty branch" (decide (hint_empty_arm p)) v.isNone
    ck "empty branch index error" (decide (hint_empty_arm (v, true))) false
    ck "list with null" (decide (hint_compare_null p)) v.isNone
    ck "list with zero" (decide (hint_compare_value p)) (v == some 0)
    ck "optional key membership" (decide (hint_key_probe p)) v.isSome
    ck "optional key lookup" (decide (hint_key_lookup p)) v.isSome
    ck "optional and literal keys" (decide (hint_multi_key p)) (v.isSome && v != some 12)
    ck "literal probe of optional key" (decide (hint_mixed_key_probe p)) (v == some 0)
  for v in [none, some 0, some Int32.minValue] do
    ck "optional signed key" (decide (hint_i32_key (v, false))) v.isSome
  for v in [none, some (0 : UInt32), some 4294967295] do
    ck "optional unsigned" (decide (hint_u32_null (v, false))) v.isNone
  for v in [none, some (0 : Float32), some 1] do
    ck "optional float" (decide (hint_float_null (v, false))) v.isNone
  for v in [none, some false, some true] do
    ck "optional bool filter" (decide (hint_bool_filter (v, false))) v.isNone
    ck "optional bool key" (decide (hint_bool_key (v, false))) v.isSome
  for v in [none, some CelTest.Tier.TIER_UNSPECIFIED, some CelTest.Tier.BASIC] do
    ck "optional enum key" (decide (hint_enum_key (v, false))) v.isSome
  for x in ([{}, {nested := some none, label := some ""},
             {child := some {}, nested := some (some {}), label := some "x", sibling := some {}}]
            : List CelTest.WithAlias) do
    ck "hinted optional label" (decide (hint_label x)) x.label.isSome
    ck "hint label null" (decide (hint_label_null x)) x.label.isNone
    ck "hint label value" (decide (hint_label_value x)) x.label.isSome
    ck "hint label not value" (decide (hint_label_not_value x)) x.label.isNone
    ck "hint label rev" (decide (hint_label_rev x)) x.label.isNone
    ck "hint label dyn" (decide (hint_label_dyn x)) x.label.isSome
    ck "hint label list null" (decide (hint_label_list_null x)) x.label.isNone
    ck "hint label map value" (decide (hint_label_map_value x)) x.label.isSome
    ck "hint label key" (decide (hint_label_key x)) x.label.isSome
    ck "hint label indexed key" (decide (hint_label_index_key x)) x.label.isSome
    ck "optional label beside empty string" (decide (hint_mixed_label x)) x.label.isSome
    ck "aliased field" (decide (alias_child x)) x.child.isSome
    ck "aliased dynamic field" (decide (alias_dyn_child x)) x.child.isSome
    ck "aliased field null" (decide (alias_child_null x)) x.child.isNone
    ck "aliased field value" (decide (alias_child_value x)) x.child.isSome
    ck "outer presence" (decide (alias_nested_has x)) x.nested.isSome
    ck "inner null" (decide (alias_nested_null x)) x.nested.join.isNone
    ck "presence before default" (decide (alias_sibling x)) x.sibling.isSome
    ck "aliased default getter" (decide (alias_default x)) true

open CelCorpus in
private def checkHintedOperators (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for v in [none, some (0 : Int64), some 1] do
    let p := (v, false)
    ck "hint op add" (decide (hint_op_add p)) v.isSome
    ck "hint op reverse add" (decide (hint_op_reverse_add p)) v.isSome
    ck "hint op negated" (decide (hint_op_negated p)) false
    ck "hint op absorbed" (decide (hint_op_absorbed p)) true
    ck "hint op sub" (decide (hint_op_sub p)) (v == some 1)
    ck "hint op mul" (decide (hint_op_mul p)) v.isSome
    ck "hint op product" (decide (hint_op_product p)) (v == some 1)
    ck "hint op div" (decide (hint_op_div p)) (v == some 1)
    ck "hint op mod" (decide (hint_op_mod p)) (v == some 0)
    ck "hint op neg" (decide (hint_op_neg p)) v.isSome
    ck "hint op neg value" (decide (hint_op_neg_value p)) (v == some 1)
    ck "hint op order" (decide (hint_op_order p)) v.isSome
    ck "hint op reverse order" (decide (hint_op_reverse_order p)) v.isSome
    ck "hint op order error" (decide (hint_op_order_error p)) v.isSome
    ck "hint op order key" (decide (hint_op_order_key p)) v.isSome
    ck "hint op scalar eq" (decide (hint_op_scalar_eq p)) (v == some 0)
    ck "hint op scalar ne" (decide (hint_op_scalar_ne p)) (v != some 0)
    ck "hint op chain" (decide (hint_op_chain p)) (v == some 1)
    ck "hint op computed" (decide (hint_op_computed p)) v.isSome
  ck "hint addition overflow" (decide (hint_op_add (some Int64.maxValue, false))) false
  ck "hint negation overflow" (decide (hint_op_neg (some Int64.minValue, false))) false
  ck "hint multiplication overflow" (decide (hint_op_mul (some Int64.maxValue, false))) false
  for s in [none, some "", some "a", some "ax", some "b"] do
    let x : CelTest.WithAlias := {label := s}
    ck "hint text concat" (decide (hint_text_concat x)) s.isSome
    ck "hint text reverse concat" (decide (hint_text_reverse_concat x)) s.isSome
    ck "hint text negated" (decide (hint_text_negated x)) false
    ck "hint text absorbed" (decide (hint_text_absorbed x)) true
    ck "hint text value key" (decide (hint_text_value_key x)) (s == some "a")
    ck "hint text join" (decide (hint_text_join x)) (s == some "a")
    ck "hint text double" (decide (hint_text_double x)) s.isSome
    ck "hint text order" (decide (hint_text_order x)) (s.any (· < "b"))
    ck "hint text eq" (decide (hint_text_eq x)) (s == some "a")
    ck "hint text starts" (decide (hint_text_starts x)) (s.any (·.startsWith "a"))
    ck "hint text ends" (decide (hint_text_ends x)) (s.any fun t => !t.endsWith "x")
    ck "hint text infix" (decide (hint_text_infix x)) (s.any (·.contains "a"))
    ck "hint text arg" (decide (hint_text_arg x)) (s.any fun t => "abc".startsWith t)
    ck "hint text matches" (decide (hint_text_matches x)) (s.any (·.startsWith "a"))
    ck "hint text length" (decide (hint_text_length x)) (s == some "")
    ck "hint text method key" (decide (hint_text_method_key x)) s.isSome
    ck "hint text method null" (decide (hint_text_method_null x)) s.isSome
  for v in [none, some Int32.minValue, some Int32.maxValue] do
    ck "hint signed sum" (decide (hint_i32_sum (v, false))) (v == some Int32.maxValue)
    ck "hint wide negation" (decide (hint_i32_neg (v, false))) (v == some Int32.minValue)
  for v in [none, some 0, some (4294967295 : UInt32)] do
    ck "hint unsigned sum" (decide (hint_u32_sum (v, false))) (v == some 4294967295)
  for v in [none, some 0, some (16777216 : Float32)] do
    ck "hint binary64 sum" (decide (hint_float_sum (v, false))) (v == some 16777216)
  for v in [none, some "".toUTF8, some "a".toUTF8] do
    ck "hint bytes append" (decide (hint_bytes_concat (v, false))) v.isSome
    ck "hint bytes prefix" (decide (hint_bytes_prefix (v, false))) (v == some "a".toUTF8)
  for v in [none, some #[], some #[(1 : Int32)]] do
    ck "hint list append" (decide (hint_seq_concat (v, false))) v.isSome
    ck "hint wide list append" (decide (hint_seq_sum (v, false))) (v == some #[1])
    ck "hint list equality" (decide (hint_seq_eq (v, false))) (v == some #[1])
    ck "hint list inequality" (decide (hint_seq_rev (v, false))) (v != some #[1])
    ck "hint list size and membership" (decide (hint_seq_guard (v, false))) (v == some #[1])
    ck "hint list iteration" (decide (hint_seq_all (v, false))) v.isSome
  let entry := fun (i : Int32) => Std.HashMap.ofList [("a", i)]
  for v in [none, some {}, some (entry 0), some (entry 1)] do
    let one := v.any fun m => m["a"]? == some 1
    ck "hint map equality" (decide (hint_map_eq (v, false))) one
    ck "hint map inequality" (decide (hint_map_rev (v, false))) (!one)
    ck "hint map value addition" (decide (hint_map_add (v, false))) (v.any (·.contains "a"))
  for v in [none, some #[], some #[entry 1]] do
    ck "hint append empty map" (decide (hint_append_map (v, false))) v.isSome
    ck "hint prepend empty map" (decide (hint_prepend_map (v, false))) v.isSome
  for v in [none, some CelTest.Tier.TIER_UNSPECIFIED, some CelTest.Tier.BASIC] do
    ck "hint enum sum" (decide (hint_enum_sum (v, false))) (v == some .BASIC)

open CelCorpus in
private def checkCollectionStorage (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for v in [none, some #[], some #[(1 : Int32)], some #[2], some #[1,2]] do
    let empty := v.any (·.isEmpty)
    let nonempty := v.any fun xs => !xs.isEmpty
    let single := v.any (·.size == 1)
    let hasOne := v.any (·.contains 1)
    for b in [true, false] do
      let p := (v,b)
      ck "list exists" (decide (store_list_exists p)) nonempty
      ck "list all" (decide (store_list_all p)) v.isSome
      ck "list no match" (decide (store_list_no_match p)) empty
      ck "list one" (decide (store_list_one p)) single
      ck "index exists" (decide (store_index_exists p)) nonempty
      ck "index all" (decide (store_index_all p)) v.isSome
      ck "map exists" (decide (store_map_exists p)) nonempty
      ck "map all" (decide (store_map_all p)) v.isSome
      ck "list size" (decide (store_list_size p)) empty
      ck "list filter" (decide (store_list_filter p)) hasOne
      ck "list map" (decide (store_list_map p)) hasOne
      ck "map index" (decide (store_map_index p)) nonempty
      ck "size neg" (decide (store_size_neg p)) nonempty
      ck "empty guard" (decide (store_empty_guard p)) true
      ck "empty not" (decide (store_empty_not p)) false
      ck "iter absorb" (decide (store_iter_absorb p)) true
      ck "mix exists" (decide (store_mix_exists p)) nonempty
      ck "mix empty" (decide (store_mix_empty p)) empty
      ck "mix literal" (decide (store_mix_literal p)) true
      ck "mix literal rev" (decide (store_mix_literal_rev p)) true
      ck "mix if" (decide (store_mix_if p)) (!p.2 || nonempty)
      ck "mix else" (decide (store_mix_else p)) (p.2 || nonempty)
      ck "mix null" (decide (store_mix_null p)) v.isNone
      ck "mix nonempty" (decide (store_mix_nonempty p)) nonempty
  let entry := fun (key : String) => Std.HashMap.ofList [(key, (1 : Int32))]
  for v in [none, some {}, some (entry "a"), some (entry "b")] do
    let p := (v,false)
    let hasA := v.any (·.contains "a")
    let empty := v.any (·.isEmpty)
    ck "dict all" (decide (store_dict_all p)) v.isSome
    ck "dict exists" (decide (store_dict_exists p)) hasA
    ck "dict size" (decide (store_dict_size p)) empty
    ck "dict mix" (decide (store_dict_mix p)) hasA
    ck "dict rev" (decide (store_dict_rev p)) v.isNone
  for xs in ([#[], #[none], #[some 2], #[none, some 2], #[some 1, some 2],
      #[none, none], #[some 2, some 2]] : List (Array (Option Int32))) do
    let p := (xs,false)
    let hasOne := xs.contains (some 1)
    let hasTwo := xs.contains (some 2)
    let eqTwo := xs == #[some 2]
    let unique := xs.toList.eraseDups.length == xs.size
    ck "elem contains" (decide (store_elem_contains p)) hasTwo
    ck "elem in" (decide (store_elem_in p)) hasTwo
    ck "elem one" (decide (store_elem_one p)) hasOne
    ck "elem neg" (decide (store_elem_neg p)) (!hasTwo)
    ck "elem unique" (decide (store_elem_unique p)) unique
    ck "elem eq" (decide (store_elem_eq p)) eqTwo
    ck "elem rev" (decide (store_elem_rev p)) eqTwo
    ck "elem ne" (decide (store_elem_ne p)) (!eqTwo)
    ck "elem null" (decide (store_elem_null p)) (xs.contains none)
    ck "elem none" (decide (store_elem_none p)) (xs.contains none)
    ck "elem exists" (decide (store_elem_exists p)) hasTwo
    ck "elem composed" (decide (store_elem_composed p)) hasTwo
    ck "elem nested unique" (decide (store_elem_nested_unique p)) unique

open CelCorpus in
private def checkBooleanStorage (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for p in [(true,true), (true,false), (false,true), (false,false)] do
    ck "bool then" (decide (store_bool_then p)) p.1
    ck "bool else" (decide (store_bool_else p)) true
    ck "bool guard" (decide (store_bool_guard p)) (p.2 && p.1)
    ck "bool rev" (decide (store_bool_rev p)) (p.2 || p.1)
    ck "bool neg" (decide (store_bool_neg p)) (!p.1)
    ck "bool nested" (decide (store_bool_nested p)) (!p.1)
    ck "keys flag" (decide (store_keys_flag p)) true
  for v in [none, some true, some false] do
    let yes := v == some true
    let no := v == some false
    for b in [true, false] do
      let p := (v,b)
      ck "option input" (decide (store_option_input p)) yes
      ck "option then" (decide (store_option_then p)) yes
      ck "option else" (decide (store_option_else p)) true
      ck "option guard" (decide (store_option_guard p)) (p.2 && yes)
      ck "option rev" (decide (store_option_rev p)) (p.2 || yes)
      ck "option neg" (decide (store_option_neg p)) no
      ck "option nested" (decide (store_option_nested p)) no
      ck "option absorb" (decide (store_option_absorb p)) true
      ck "option logic" (decide (store_option_logic p)) yes
      ck "option logic neg" (decide (store_option_logic_neg p)) no
      ck "option body" (decide (store_option_body p)) yes
      ck "option filter" (decide (store_option_filter p)) no
      ck "option preserve" (decide (store_option_preserve p)) v.isNone
      ck "option stored" (decide (store_option_stored p)) yes
      ck "option other" (decide (store_option_other p)) (if p.2 then yes else no)
      ck "option branch" (decide (store_option_branch p)) yes
      ck "option quantified" (decide (store_option_quantified p)) yes
      ck "option not all" (decide (store_option_not_all p)) no
      ck "option lazy" (decide (store_option_lazy p)) (!p.2 || yes)

open CelCorpus in
private def checkLiteralStorage (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for p in [((1 : Int64),true), (-1,false), (Int64.minValue,false), (Int64.maxValue,true)] do
    ck "keys first" (decide (store_keys_first p)) true
    ck "keys last" (decide (store_keys_last p)) true
    ck "keys outer" (decide (store_keys_outer p)) true
    ck "keys reverse" (decide (store_keys_reverse p)) true
    ck "keys if" (decide (store_keys_if p)) true
    ck "keys then" (decide (store_keys_then p)) p.2
    ck "keys else" (decide (store_keys_else p)) p.2
    ck "keys index" (decide (store_keys_index p)) true
    ck "keys nested" (decide (store_keys_nested p)) true
    ck "keys iter" (decide (store_keys_iter p)) true
    ck "keys not" (decide (store_keys_not p)) true
    ck "keys add" (decide (store_keys_add p)) true
    ck "keys add rev" (decide (store_keys_add_rev p)) true
    ck "keys transform" (decide (store_keys_transform p)) true
    ck "keys empty" (decide (store_keys_empty p)) true
    ck "keys value" (decide (store_keys_value p)) true
    ck "keys value rev" (decide (store_keys_value_rev p)) true
    ck "keys nested empty" (decide (store_keys_nested_empty p)) true
    ck "keys values if" (decide (store_keys_values_if p)) p.2
  for p in [(none,true), (none,false), (some (1 : Int64),false), (some 4,true)] do
    ck "key opt first" (decide (store_key_opt_first p)) p.1.isSome
    ck "key opt last" (decide (store_key_opt_last p)) p.1.isSome
    ck "key opt guard" (decide (store_key_opt_guard p)) (p.2 || p.1.isSome)
    ck "key opt neg" (decide (store_key_opt_neg p)) false
  for p in [((1 : UInt64),false), (18446744073709551615,true)] do
    ck "keys unsigned" (decide (store_keys_unsigned p)) true
    ck "keys uint rev" (decide (store_keys_uint_rev p)) true
  for p in [("",false), ("x",true)] do
    ck "keys string" (decide (store_keys_string p)) true
    ck "keys text rev" (decide (store_keys_text_rev p)) true
  for v in [none, some {}, some (Std.HashMap.ofList [((1 : Int64), (1 : Int64))])] do
    let p := (v,(1 : Int64))
    ck "keys optional" (decide (store_keys_optional p)) v.isNone
    ck "keys optional rev" (decide (store_keys_optional_rev p)) (v.any (·.isEmpty))
    ck "keys optional if" (decide (store_keys_optional_if p)) true
    ck "keys optional iter" (decide (store_keys_optional_iter p)) (v.any (·.contains 1))
    ck "keys optional append" (decide (store_keys_optional_append p)) true

open CelCorpus in
private def checkOptionalBranches (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for xs in [#[], #[none], #[some false], #[some true], #[none, some false], #[some true, none]] do
    let yes := xs.all (· == some true)
    let no := xs.all (· == some false)
    let nulls := xs.all Option.isNone
    for b in [true, false] do
      let p := (xs,b)
      ck "branch then" (decide (opt_branch_then p)) no
      ck "branch else" (decide (opt_branch_else p)) no
      ck "branch condition" (decide (opt_branch_condition p)) no
      ck "branch not" (decide (opt_branch_not p)) no
      ck "branch or" (decide (opt_branch_or p)) yes
      ck "branch and" (decide (opt_branch_and p)) no
      ck "branch then or" (decide (opt_branch_then_or p)) no
      ck "branch else and" (decide (opt_branch_else_and p)) yes
      ck "branch nested" (decide (opt_branch_nested p)) no
      ck "branch both" (decide (opt_branch_both p)) no
      ck "branch skip" (decide (opt_branch_skip p)) true
      ck "branch absorb" (decide (opt_branch_absorb p)) true
      ck "branch null" (decide (opt_branch_null p)) nulls
      ck "branch wrapped" (decide (opt_branch_wrapped p)) nulls
      ck "branch eq" (decide (opt_branch_eq p)) no
      ck "branch exists" (decide (opt_branch_exists p)) (xs.contains (some false))
      ck "branch filter" (decide (opt_branch_filter p)) no
      let present := xs.all Option.isSome
      ck "conditional in Bool list" (decide (composed_b_size p)) present
      ck "conditional first in Bool list" (decide (composed_b_rev p)) present
      ck "conditional in Bool map" (decide (composed_b_map p)) present
      ck "conditional first in Bool map" (decide (composed_b_map_rev p)) present
      ck "conditional list equality" (decide (composed_b_eq p)) yes
      ck "reversed conditional list equality" (decide (composed_b_eq_rev p)) yes
      ck "conditional map lookup" (decide (composed_b_lookup p)) yes
      ck "conditional else arm" (decide (composed_b_nested p)) yes
      ck "conditional then arm" (decide (composed_b_nested_rev p)) yes
      ck "nested conditional in Bool list" (decide (composed_b_nested_size p)) present
      ck "unselected arm" (decide (composed_b_skip p)) true
      ck "absorb missing Bool" (decide (composed_b_mask p)) true
      ck "negate missing Bool" (decide (composed_b_not p)) present
      ck "nested lists of Booleans" (decide (composed_b_wrapped p)) yes
      ck "select stored Bool" (decide (composed_b_selected p)) yes
      ck "dynamic list permits null" (decide (composed_b_dynamic p)) true
      ck "dynamic list preserves null" (decide (composed_b_dynamic_null p)) nulls
      ck "two nullable siblings" (decide (composed_b_pair p)) true
      ck "declared array in Bool list" (decide (composed_d_array p)) present
      ck "declared array in Bool map" (decide (composed_d_map p)) present

open CelCorpus in
private def checkOptionalAppend (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for v in [none, some #[], some #[(1 : Int32)], some #[2], some #[1,2]] do
    let p := (v,false)
    let empty := v.any (·.isEmpty)
    let nonempty := v.any fun xs => !xs.isEmpty
    ck "append left" (decide (opt_append_left p)) true
    ck "append right" (decide (opt_append_right p)) true
    ck "append first" (decide (opt_append_first p)) v.isNone
    ck "append last" (decide (opt_append_last p)) v.isNone
    ck "append left elem" (decide (opt_append_left_elem p)) true
    ck "append right elem" (decide (opt_append_right_elem p)) true
    ck "append identity" (decide (opt_append_identity p)) true
    ck "append rev identity" (decide (opt_append_rev_identity p)) true
    ck "append empty" (decide (opt_append_empty p)) empty
    ck "append neg" (decide (opt_append_neg p)) nonempty
    ck "append null in" (decide (opt_append_null_in p)) v.isNone
    ck "append iter" (decide (opt_append_iter p)) v.isSome
    ck "append nested" (decide (opt_append_nested p)) v.isNone
    ck "append nested rev" (decide (opt_append_nested_rev p)) v.isNone
    ck "append chained" (decide (opt_append_chained p)) v.isNone
    ck "append nested value" (decide (opt_append_nested_value p)) (v == some #[2])
    ck "append raw" (decide (opt_append_raw p)) v.isSome
    ck "append raw rev" (decide (opt_append_raw_rev p)) v.isSome
  for v in [none, some ((1 : Int64),true), some (2,false)] do
    let p := (v,((3 : Int64),false))
    ck "append record left" (decide (opt_append_record_left p)) true
    ck "append record right" (decide (opt_append_record_right p)) true
    ck "append record null" (decide (opt_append_record_null p)) v.isNone
    ck "append record rev" (decide (opt_append_record_rev p)) true
    ck "append record inner" (decide (opt_append_record_inner p)) true
    ck "append record guard" (decide (opt_append_record_guard p)) (v.any (·.1 == 1))

open CelCorpus in
private def checkOptionalEnums (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let samples : List (Array (Option CelTest.Tier)) :=
    [#[], #[none], #[some .BASIC], #[some .TIER_UNSPECIFIED], #[none, some .BASIC], #[none, none],
     #[some .BASIC, some .BASIC], #[some .PREMIUM, some .BASIC], #[some .BASIC, none],
     #[some (.«Unknown.Value» 1)], #[some .BASIC, some (.«Unknown.Value» 1)],
     #[some (.«Unknown.Value» (-1))], #[some (.«Unknown.Value» 1), some .BASIC]]
  for xs in samples do
    let p := (xs,false)
    let ns := xs.map (·.map CelTest.Tier.toInt32)
    let basic := ns.contains (some 1)
    let hasNull := ns.contains none
    let one := ns == #[some 1]
    let unique := ns.toList.eraseDups.length == ns.size
    ck "e unique" (decide (carrier_e_unique xs)) unique
    ck "e filter" (decide (carrier_e_filter xs)) unique
    ck "e map" (decide (carrier_e_map xs)) unique
    ck "e member" (decide (carrier_e_member xs)) basic
    ck "e contains" (decide (carrier_e_contains xs)) basic
    ck "e eq" (decide (carrier_e_eq xs)) one
    ck "e rev" (decide (carrier_e_rev xs)) one
    ck "e null" (decide (carrier_e_null xs)) hasNull
    ck "e null eq" (decide (carrier_e_null_eq xs)) (ns == #[none])
    ck "e wrapped" (decide (carrier_e_wrapped xs)) (!one)
    ck "e pair" (decide (carrier_e_pair xs)) (ns.size ≥ 2 && ns[0]? == ns[1]?)
    ck "l unique" (decide (carrier_l_unique xs.toList)) unique
    ck "l contains" (decide (carrier_l_contains xs.toList)) basic
    ck "l eq" (decide (carrier_l_eq xs.toList)) one
    let rows := xs.map fun x => #[x]
    ck "n unique" (decide (carrier_n_unique rows)) unique
    ck "n member" (decide (carrier_n_member rows)) basic
    ck "n contains" (decide (carrier_n_contains rows)) basic
    ck "n eq" (decide (carrier_n_eq rows)) one
    ck "n nested null" (decide (carrier_n_nested_null rows)) hasNull
    ck "n mapped" (decide (carrier_n_mapped rows)) unique
    let maps := xs.map fun x => Std.HashMap.ofList [("x",x)]
    ck "m unique" (decide (carrier_m_unique maps)) unique
    ck "m member" (decide (carrier_m_member maps)) basic
    ck "m contains" (decide (carrier_m_contains maps)) basic
    ck "m eq" (decide (carrier_m_eq maps)) one
    ck "m get" (decide (carrier_m_get maps)) unique
    -- A deferred traversal sees the protobuf number, including aliases
    -- represented by Unknown.Value and leaves inside other containers.
    let positive := ns.all (fun n => n.any (· > 0))
    let single := (ns.filter (· == some 1)).size == 1
    let first := ns[0]? == some (some 1)
    ck "deferred nullable unique" (decide (boundary_e_unique xs)) unique
    ck "deferred nullable order" (decide (boundary_e_positive xs)) positive
    ck "deferred nullable filter" (decide (boundary_e_count xs)) single
    ck "deferred nullable conversion" (decide (boundary_e_integer xs)) basic
    ck "deferred nullable lookup" (decide (boundary_e_single xs)) single
    ck "deferred nullable index" (decide (boundary_e_index xs)) first
    ck "deferred nullable arithmetic" (decide (boundary_e_add xs)) (basic && !hasNull)
    ck "deferred nullable chain" (decide (boundary_e_chain xs)) unique
    ck "deferred list" (decide (boundary_l_unique xs.toList)) unique
    ck "deferred list lookup" (decide (boundary_l_check xs.toList)) single
    ck "deferred rows" (decide (boundary_n_unique rows)) unique
    ck "deferred row traversal" (decide (boundary_n_inner rows)) basic
    ck "deferred maps" (decide (boundary_m_unique maps)) unique
    ck "deferred map traversal" (decide (boundary_m_inner maps)) basic
    if !hasNull then
      let tiers := xs.filterMap id
      ck "deferred enum unique" (decide (boundary_t_unique tiers)) unique
      ck "deferred enum order" (decide (boundary_t_positive tiers)) positive
      ck "deferred enum filter" (decide (boundary_t_count tiers)) single
      ck "deferred enum conversion" (decide (boundary_t_integer tiers)) basic
      ck "deferred enum lookup" (decide (boundary_t_single tiers)) single
      ck "deferred enum index" (decide (boundary_t_index tiers)) first
      ck "deferred enum arithmetic" (decide (boundary_t_add tiers)) basic
      ck "deferred enum chain" (decide (boundary_t_chain tiers)) unique
    ck "leaf in" (decide (opt_leaf_in p)) basic
    ck "leaf contains" (decide (opt_leaf_contains p)) basic
    ck "leaf null" (decide (opt_leaf_null p)) hasNull
    ck "leaf unique" (decide (opt_leaf_unique p)) unique
    ck "leaf eq" (decide (opt_leaf_eq p)) one
    ck "leaf rev" (decide (opt_leaf_rev p)) one
    ck "leaf not in" (decide (opt_leaf_not_in p)) (!basic)
    ck "leaf no null" (decide (opt_leaf_no_null p)) (!hasNull)
    ck "leaf ne" (decide (opt_leaf_ne p)) (!one)
    ck "leaf unknown" (decide (opt_leaf_unknown p)) (ns.contains (some (-1)))
    ck "leaf exists" (decide (opt_leaf_exists p)) basic
    ck "leaf read" (decide (opt_leaf_read p)) (ns[0]? == some (some 1))
    ck "leaf concat" (decide (opt_leaf_concat p)) basic
    ck "leaf concat rev" (decide (opt_leaf_concat_rev p)) hasNull
    ck "sparse in" (decide (opt_sparse_in p)) basic
    ck "sparse contains" (decide (opt_sparse_contains p)) basic
    ck "sparse null" (decide (opt_sparse_null p)) hasNull
    ck "sparse unique" (decide (opt_sparse_unique p)) unique
    ck "sparse eq" (decide (opt_sparse_eq p)) one
    ck "sparse rev" (decide (opt_sparse_rev p)) one
    -- A missing index is an error even under negation. A stored null is
    -- a valid probe that misses the integer key.
    let first := ns[0]? == some (some 1)
    ck "filtered enum miss" (decide (composed_e_miss p)) (ns[0]?.any (· != some 1))
    ck "filtered enum hit" (decide (composed_e_hit p)) first
    ck "filtered enum equals number" (decide (composed_e_eq p)) first
    ck "filtered enum lookup" (decide (composed_e_lookup p)) first
    ck "enum key iteration" (decide (composed_e_keys p)) (ns.all (· == some 1))
    ck "filtered enum key iteration" (decide (composed_e_filtered_keys p)) basic
    ck "filtered enum arithmetic" (decide (composed_e_filtered_sum p)) first
    ck "mapped enum key" (decide (composed_e_filter_map p)) first
    ck "enum array membership" (decide (composed_e_in p)) one
    ck "contains enum array" (decide (composed_e_contains p)) one
    ck "filtered array membership" (decide (composed_e_filter_in p)) one
    ck "contains filtered array" (decide (composed_e_filter_contains p)) one
    ck "mapped array membership" (decide (composed_e_map_in p)) one
    ck "contains twice filtered array" (decide (composed_e_double_filter p)) one
    ck "nested enum arrays" (decide (composed_e_nested p)) one
    ck "absorb missing enum index" (decide (composed_e_absorb p)) true
    ck "sparse enum array membership" (decide (composed_s_in p)) one
    ck "contains sparse enum array" (decide (composed_s_contains p)) one
    ck "filtered sparse enum key" (decide (composed_s_probe p)) first
    let m := (Std.HashMap.ofList [("k", xs[0]?.join)], false)
    ck "enum map membership" (decide (composed_m_map_in m)) first
    ck "contains enum map" (decide (composed_m_map_contains m)) first
    let outer := (some xs,false)
    ck "outer in" (decide (opt_outer_in outer)) basic
    ck "outer contains" (decide (opt_outer_contains outer)) basic
    ck "outer null" (decide (opt_outer_null outer)) hasNull
    ck "outer unique" (decide (opt_outer_unique outer)) unique
    ck "outer eq" (decide (opt_outer_eq outer)) one
    ck "outer rev" (decide (opt_outer_rev outer)) one
    ck "outer not" (decide (opt_outer_not outer)) (!basic)
    ck "outer guard" (decide (opt_outer_guard outer)) true
    for nested in [xs.map some, xs.map (fun v => if v.isSome then some v else none)] do
      let inner := (nested,false)
      ck "o unique" (decide (carrier_o_unique nested)) unique
      ck "o member" (decide (carrier_o_member nested)) basic
      ck "o contains" (decide (carrier_o_contains nested)) basic
      ck "o eq" (decide (carrier_o_eq nested)) one
      ck "o null" (decide (carrier_o_null nested)) hasNull
      ck "nested in" (decide (opt_nested_in inner)) basic
      ck "nested contains" (decide (opt_nested_contains inner)) basic
      ck "nested null" (decide (opt_nested_null inner)) hasNull
      ck "nested unique" (decide (opt_nested_unique inner)) unique
      ck "nested eq" (decide (opt_nested_eq inner)) one
      ck "nested rev" (decide (opt_nested_rev inner)) one
      ck "nested filtered enum key" (decide (composed_n_probe inner)) first
      ck "contains nested filtered enums" (decide (composed_n_find inner)) one
  for key in [(0 : Int64), 4294967296] do
    let m := (Std.HashMap.ofList [(key, CelTest.Tier.BASIC)], false)
    ck "preserve map key width" (decide (composed_k_width m)) (key == 0)
  let missing : Option (Array (Option CelTest.Tier)) × Bool := (none,false)
  for test in [decide (opt_outer_in missing), decide (opt_outer_not missing),
               decide (opt_outer_contains missing), decide (opt_outer_unique missing),
               decide (opt_outer_null missing), decide (opt_outer_eq missing),
               decide (opt_outer_rev missing)] do
    ck "absent enum array" test false
  ck "absent enum array error absorbed" (decide (opt_outer_guard missing)) true
  let mixed : Array (Option (Option CelTest.Tier)) × Bool := (#[none, some none],false)
  ck "distinct optional depths both represent null" (decide (opt_nested_unique mixed)) false

open CelCorpus in
private def checkLoweredStorage (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for flag in [false, true] do
    ck "storage c arr all" (decide (storage_c_arr_all flag)) (!flag)
    ck "storage c arr exists" (decide (storage_c_arr_exists flag)) flag
    ck "storage c arr one" (decide (storage_c_arr_one flag)) flag
    ck "storage c arr filter" (decide (storage_c_arr_filter flag)) flag
    ck "storage c arr map" (decide (storage_c_arr_map flag)) true
    ck "storage c arr chain" (decide (storage_c_arr_chain flag)) flag
    ck "storage c arr index" (decide (storage_c_arr_index flag)) flag
    ck "storage c arr concat" (decide (storage_c_arr_concat flag)) flag
    ck "storage c map all" (decide (storage_c_map_all flag)) (!flag)
    ck "storage c map exists" (decide (storage_c_map_exists flag)) flag
    ck "storage c map one" (decide (storage_c_map_one flag)) flag
    ck "storage c map filter" (decide (storage_c_map_filter flag)) flag
    ck "storage c map map" (decide (storage_c_map_map flag)) true
    ck "storage c map chain" (decide (storage_c_map_chain flag)) flag
    ck "storage c map index" (decide (storage_c_map_index flag)) flag
    ck "storage c map add" (decide (storage_c_map_add flag)) (!flag)
    ck "storage c map get" (decide (storage_c_map_get flag)) flag
    ck "storage c arr get" (decide (storage_c_arr_get flag)) flag
    ck "storage c arr none" (decide (storage_c_arr_none flag)) (!flag)
    ck "storage c map key" (decide (storage_c_map_key flag)) flag
    ck "storage c key list" (decide (storage_c_key_list flag)) flag
    ck "storage c key list rev" (decide (storage_c_key_list_rev flag)) flag
    ck "storage c key branch" (decide (storage_c_key_branch flag)) flag
    ck "storage c key reuse" (decide (storage_c_key_reuse flag)) flag
    ck "storage c key reuse rev" (decide (storage_c_key_reuse_rev flag)) flag
    ck "storage c key neg" (decide (storage_c_key_neg flag)) flag
    ck "storage c key sum" (decide (storage_c_key_sum flag)) flag
    ck "storage c key sibling" (decide (storage_c_key_sibling flag)) true
    ck "storage c key empty" (decide (storage_c_key_empty flag)) flag
    ck "storage c key empty rev" (decide (storage_c_key_empty_rev flag)) (!flag)
    ck "storage c keys all" (decide (storage_c_keys_all flag)) (!flag)
    ck "storage c keys exists" (decide (storage_c_keys_exists flag)) flag
    ck "storage c keys one" (decide (storage_c_keys_one flag)) flag
    ck "storage c keys filter" (decide (storage_c_keys_filter flag)) flag
    ck "storage c keys map" (decide (storage_c_keys_map flag)) true
  let bits : List (Array (Option Bool)) :=
    [#[], #[none], #[some true], #[some false], #[some true, some false], #[none, some true]]
  for xs in bits do
    let p := (xs, false)
    let ok := xs.all Option.isSome
    let yes := xs.all (· == some true)
    let no := xs.all (· == some false)
    ck "b dyn list" (decide (carrier_b_dyn_list p)) true
    ck "b rev" (decide (carrier_b_rev p)) ok
    ck "b dyn rev" (decide (carrier_b_dyn_rev p)) true
    ck "b map" (decide (carrier_b_map p)) ok
    ck "b dyn map" (decide (carrier_b_dyn_map p)) true
    ck "b map rev" (decide (carrier_b_map_rev p)) ok
    ck "b dyn map rev" (decide (carrier_b_dyn_map_rev p)) true
    ck "b lookup" (decide (carrier_b_lookup p)) ok
    ck "b dyn lookup" (decide (carrier_b_dyn_lookup p)) true
    ck "b select" (decide (carrier_b_select p)) ok
    ck "b dyn select" (decide (carrier_b_dyn_select p)) true
    ck "s dyn rev" (decide (carrier_s_dyn_rev p)) true
    ck "s dyn map" (decide (carrier_s_dyn_map p)) true
    ck "s map rev" (decide (carrier_s_map_rev p)) ok
    ck "s dyn map rev" (decide (carrier_s_dyn_map_rev p)) true
    ck "s dyn lookup" (decide (carrier_s_dyn_lookup p)) true
    ck "s select" (decide (carrier_s_select p)) ok
    ck "s dyn select" (decide (carrier_s_dyn_select p)) true
    ck "storage b index" (decide (storage_b_index p)) ok
    ck "storage b index rev" (decide (storage_b_index_rev p)) ok
    ck "storage b lookup" (decide (storage_b_lookup p)) ok
    ck "storage b lookup rev" (decide (storage_b_lookup_rev p)) ok
    ck "storage b select" (decide (storage_b_select p)) ok
    ck "storage b deep" (decide (storage_b_deep p)) ok
    ck "storage b nested" (decide (storage_b_nested p)) ok
    ck "storage b branch" (decide (storage_b_branch p)) ok
    ck "storage b branch rev" (decide (storage_b_branch_rev p)) ok
    ck "storage b concat" (decide (storage_b_concat p)) ok
    ck "storage b transform" (decide (storage_b_transform p)) ok
    ck "storage b binder" (decide (storage_b_binder p)) ok
    ck "storage b map" (decide (storage_b_map p)) ok
    ck "storage b map rev" (decide (storage_b_map_rev p)) ok
    ck "storage b eq" (decide (storage_b_eq p)) yes
    ck "storage b logic" (decide (storage_b_logic p)) no
    ck "storage b guard" (decide (storage_b_guard p)) true
    ck "storage b error" (decide (storage_b_error p)) ok
    ck "storage b arm" (decide (storage_b_arm p)) yes
    ck "storage b skip" (decide (storage_b_skip p)) true
    ck "storage b fold" (decide (storage_b_fold p)) ok
    ck "storage b branch map" (decide (storage_b_branch_map p)) ok
    ck "storage b raw" (decide (storage_b_raw p)) ok
    ck "storage b raw rev" (decide (storage_b_raw_rev p)) ok
    ck "storage b raw map" (decide (storage_b_raw_map p)) ok
    ck "storage b raw index" (decide (storage_b_raw_index p)) ok
  let values : List (Option CelTest.Tier) :=
    [none, some .BASIC, some .TIER_UNSPECIFIED, some .PREMIUM, some (.«Unknown.Value» 1)]
  for xs in [#[], #[none, some .BASIC]] ++ values.map (fun v => #[v]) do
    let p := (xs, #[(1 : Int64)])
    let one := xs.map (·.map CelTest.Tier.toInt32) == #[some 1]
    let hasNull := xs.any Option.isNone
    ck "storage e in" (decide (storage_e_in p)) true
    ck "storage e rev" (decide (storage_e_rev p)) true
    ck "storage e size" (decide (storage_e_size p)) true
    ck "storage e first" (decide (storage_e_first p)) one
    ck "storage e second" (decide (storage_e_second p)) one
    ck "storage e get" (decide (storage_e_get p)) one
    ck "storage e dot" (decide (storage_e_dot p)) one
    ck "storage e branch" (decide (storage_e_branch p)) one
    ck "storage e other" (decide (storage_e_other p)) one
    ck "storage e pair" (decide (storage_e_pair p)) true
    ck "storage e inner" (decide (storage_e_inner p)) one
    ck "storage e concat" (decide (storage_e_concat p)) one
    ck "storage e concat rev" (decide (storage_e_concat_rev p)) one
    ck "storage e mix" (decide (storage_e_mix p)) one
    ck "storage e walk" (decide (storage_e_walk p)) one
    ck "storage e search" (decide (storage_e_search p)) hasNull
    ck "storage e append" (decide (storage_e_append p)) one
    ck "storage e nested" (decide (storage_e_nested p)) one
    ck "storage s in" (decide (storage_s_in p)) true
    ck "storage s rev" (decide (storage_s_rev p)) true
    ck "storage s first" (decide (storage_s_first p)) one
    ck "storage s branch" (decide (storage_s_branch p)) one
    ck "storage s concat" (decide (storage_s_concat p)) one
  let maps : List (Std.HashMap String (Option CelTest.Tier)) :=
    {} :: values.map (fun v => Std.HashMap.ofList [("x", v)])
  for m in maps do
    let p := (m, Std.HashMap.ofList [("x", (1 : Int64))])
    let one := m["x"]?.join.map CelTest.Tier.toInt32 == some 1
    let ok := m.isEmpty || one
    ck "storage m in" (decide (storage_m_in p)) true
    ck "storage m rev" (decide (storage_m_rev p)) true
    ck "storage m size" (decide (storage_m_size p)) true
    ck "storage m first" (decide (storage_m_first p)) one
    ck "storage m second" (decide (storage_m_second p)) one
    ck "storage m get" (decide (storage_m_get p)) one
    ck "storage m dot" (decide (storage_m_dot p)) one
    ck "storage m branch" (decide (storage_m_branch p)) one
    ck "storage m other" (decide (storage_m_other p)) one
    ck "storage m pair" (decide (storage_m_pair p)) true
    ck "storage m inner" (decide (storage_m_inner p)) one
    ck "storage m lookup" (decide (storage_m_lookup p)) one
    ck "storage m iter" (decide (storage_m_iter p)) ok
    ck "storage m wrap" (decide (storage_m_wrap p)) one
    ck "storage p in" (decide (storage_p_in p)) true
    ck "storage p rev" (decide (storage_p_rev p)) true
    ck "storage p dot" (decide (storage_p_dot p)) one
    ck "storage p other" (decide (storage_p_other p)) one
    ck "storage p iter" (decide (storage_p_iter p)) ok
    ck "storage p empty" (decide (storage_p_empty p)) true
    ck "storage p empty rev" (decide (storage_p_empty_rev p)) true

open CelCorpus in
private def checkMixedLiterals (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for flag in [false,true] do
    ck "c list" (decide (carrier_c_list flag)) (!flag)
    ck "c list rev" (decide (carrier_c_list_rev flag)) flag
    ck "c map" (decide (carrier_c_map flag)) (!flag)
    ck "c map rev" (decide (carrier_c_map_rev flag)) flag
    ck "c nested" (decide (carrier_c_nested flag)) true
    ck "c inner" (decide (carrier_c_inner flag)) (!flag)
    ck "c array" (decide (carrier_c_array flag)) true
    ck "c array rev" (decide (carrier_c_array_rev flag)) true
    ck "c values" (decide (carrier_c_values flag)) true
    ck "c values rev" (decide (carrier_c_values_rev flag)) true
    ck "c byname" (decide (carrier_c_byname flag)) flag
    ck "c compare" (decide (carrier_c_compare flag)) flag
    ck "c concat" (decide (carrier_c_concat flag)) true
    ck "c concat rev" (decide (carrier_c_concat_rev flag)) true
    ck "c deep" (decide (carrier_c_deep flag)) flag
  let arrays : List (Option (Array Int64)) := [none, some #[], some #[1], some #[2]]
  for xs in arrays do
    let hit := xs.elim true (·.contains 1)
    ck "optional array then" (decide (carrier_u_left xs)) hit
    ck "optional array else" (decide (carrier_u_right xs)) hit
    ck "optional array first" (decide (carrier_u_index xs)) xs.isNone
    ck "optional array last" (decide (carrier_u_nested xs)) xs.isNone
  let maps : List (Option (Std.HashMap String Bool)) :=
    [none, some {}, some (.ofList [("x", false)]), some (.ofList [("x", true), ("a", false)])]
  for m in maps do
    let two := m.elim true (·.size == 2)
    ck "optional map then" (decide (carrier_v_left m)) two
    ck "optional map else" (decide (carrier_v_right m)) two
    ck "optional map lookup" (decide (carrier_v_index m)) m.isNone

open CelCorpus in
private def checkDynamicSiblings (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Index digits identify each permutation of the same three siblings.
  for flag in [true, false] do
    ck "mixed c array012" (decide (boundary_c_array012 flag)) true
    ck "mixed c array021" (decide (boundary_c_array021 flag)) true
    ck "mixed c array102" (decide (boundary_c_array102 flag)) true
    ck "mixed c array120" (decide (boundary_c_array120 flag)) true
    ck "mixed c array201" (decide (boundary_c_array201 flag)) true
    ck "mixed c array210" (decide (boundary_c_array210 flag)) true
    ck "mixed c array01" (decide (boundary_c_array01 flag)) true
    ck "mixed c array10" (decide (boundary_c_array10 flag)) true
    ck "mixed c map012" (decide (boundary_c_map012 flag)) true
    ck "mixed c map021" (decide (boundary_c_map021 flag)) true
    ck "mixed c map102" (decide (boundary_c_map102 flag)) true
    ck "mixed c map120" (decide (boundary_c_map120 flag)) true
    ck "mixed c map201" (decide (boundary_c_map201 flag)) true
    ck "mixed c map210" (decide (boundary_c_map210 flag)) true
    ck "mixed c map01" (decide (boundary_c_map01 flag)) true
    ck "mixed c map10" (decide (boundary_c_map10 flag)) true
    ck "mixed c listValue" (decide (boundary_c_listValue flag)) true
    ck "mixed c mapValue" (decide (boundary_c_mapValue flag)) true
    ck "mixed c innerList" (decide (boundary_c_innerList flag)) true
    ck "mixed c innerMap" (decide (boundary_c_innerMap flag)) true
    ck "mixed c deep" (decide (boundary_c_deep flag)) true
    ck "mixed c taggedLast" (decide (boundary_c_taggedLast flag)) true
    ck "mixed c masked" (decide (boundary_c_masked flag)) true
    ck "mixed c mixedKey" (decide (boundary_c_mixedKey flag)) true
    ck "mixed c mixedKeys" (decide (boundary_c_mixedKeys flag)) true
    ck "mixed c mixedKeysRev" (decide (boundary_c_mixedKeysRev flag)) true
    ck "mixed c emptyFirst" (decide (boundary_c_emptyFirst flag)) true
    ck "mixed c emptyLast" (decide (boundary_c_emptyLast flag)) true
  for a in [none, some #[], some #[(1 : Int64)]] do
    ck "mixed u mixed" (decide (boundary_u_mixed a)) true
    ck "mixed u rev" (decide (boundary_u_rev a)) true
    ck "mixed u null" (decide (boundary_u_null a)) a.isNone
    ck "mixed u two" (decide (boundary_u_two a)) a.isNone
  for m in [none, some {}, some (Std.HashMap.ofList [("x",true)])] do
    ck "mixed v mixed" (decide (boundary_v_mixed m)) true
    ck "mixed v rev" (decide (boundary_v_rev m)) true
    ck "mixed v null" (decide (boundary_v_null m)) m.isNone

open CelCorpus in
private def checkStoredKey (ck : String → Bool → Bool → IO Unit) (k : LiteralKey)
    (valid one high : Bool) : IO Unit := do
  let m := Std.HashMap.ofList [(k,true)]
  let a := #[m]
  let n := Std.HashMap.ofList [("v",m)]
  let alias : CelTest.Keyed (CelTest.KeyAlias LiteralKey) := ⟨.ofList [(k,true)]⟩
  ck "key alias equality" (decide (key_alias_eq alias)) valid
  ck "key alias inequality" (decide (key_alias_ne alias)) false
  ck "key alias masked" (decide (key_alias_mask alias)) true
  ck "chained key alias" (decide (key_alias_chain ⟨.ofList [(k,true)]⟩)) valid
  ck "optional key alias" (decide (key_alias_option ⟨.ofList [(some k,true)]⟩)) valid
  -- For malformed input neither polarity succeeds. A well-formed
  -- unsigned key at 2^63 has the same storage identity as the bad tag.
  ck "stored key lookup" (decide (stored_m_lookup m)) high
  ck "stored key lookup negated" (decide (stored_m_lookup_neg m)) (valid && !high)
  ck "stored key lookup masked" (decide (stored_m_lookup_mask m)) true
  ck "stored key count" (decide (stored_m_count m)) valid
  ck "stored key dynamic count" (decide (stored_m_count_dyn m)) valid
  ck "stored key negated count" (decide (stored_m_count_not m)) valid
  ck "stored key conditional count" (decide (stored_m_count_arm m)) valid
  ck "stored key masked count" (decide (stored_m_count_mask m)) true
  let record : CelTest.KeyEnvelope LiteralKey := ⟨m⟩
  let bundle : CelTest.Bundle (CelTest.Keys LiteralKey) := ⟨[none, some m]⟩
  ck "wrapped record equality" (decide (key_def_self record)) valid
  ck "wrapped record negation" (decide (key_def_neg record)) valid
  ck "wrapped record masked" (decide (key_def_mask record)) true
  ck "wrapped list of options" (decide (key_def_nested bundle)) valid
  ck "wrapped list negation" (decide (key_def_nested_not bundle)) valid
  ck "stored key equality" (decide (stored_m_high m)) high
  ck "stored key reverse" (decide (stored_m_reverse m)) high
  ck "stored key negation" (decide (stored_m_negated m)) (valid && !high)
  ck "stored key inequality" (decide (stored_m_unequal m)) (valid && !high)
  ck "stored key reverse inequality" (decide (stored_m_revne m)) (valid && !high)
  ck "stored key absorbed" (decide (stored_m_masked m)) true
  ck "stored key uint" (decide (stored_m_one m)) one
  ck "stored key int" (decide (stored_m_oneRev m)) one
  ck "stored key self" (decide (stored_m_self m)) valid
  ck "stored key vs empty" (decide (stored_m_empty m)) valid
  ck "stored key size mismatch" (decide (stored_m_size m)) valid
  ck "stored key Boolean result" (decide (stored_m_collect m)) one
  ck "packed null" (decide (stored_m_packed m)) false
  ck "packed negation" (decide (stored_m_negPack m)) valid
  ck "packed reverse" (decide (stored_m_notNull m)) valid
  ck "packed absorbed" (decide (stored_m_absorb m)) true
  ck "packed sibling" (decide (stored_m_other m)) valid
  ck "packed map value" (decide (stored_m_outer m)) valid
  ck "packed map reverse" (decide (stored_m_outerRev m)) valid
  ck "packed nested lists" (decide (stored_m_lists m)) valid
  ck "packed nested maps" (decide (stored_m_maps m)) valid
  ck "packed append" (decide (stored_m_append m)) valid
  ck "packed selected" (decide (stored_m_selected m)) valid
  ck "packed skipped" (decide (stored_m_skipped m)) true
  ck "packed selected null check" (decide (stored_m_selectedNull m)) valid
  ck "packed skipped null check" (decide (stored_m_maskedNull m)) true
  for opt in [none, some m] do
    ck "optional packed null" (decide (stored_o_packed opt)) opt.isNone
    ck "optional packed present" (decide (stored_o_notNull opt)) (opt.isSome && valid)
    ck "optional packed negation" (decide (stored_o_negPack opt)) (opt.isSome && valid)
    ck "optional packed equality" (decide (stored_o_one opt)) (opt.isSome && one)
    ck "optional packed reverse" (decide (stored_o_oneRev opt)) (opt.isSome && one)
    ck "optional packed absorbed" (decide (stored_o_masked opt)) true
    ck "optional packed nested" (decide (stored_o_nested opt)) opt.isNone
    ck "optional packed skipped" (decide (stored_o_discarded opt)) true
  ck "array of maps equality" (decide (stored_a_equal a)) one
  ck "array of maps inequality" (decide (stored_a_unequal a)) (valid && !one)
  ck "array of maps self" (decide (stored_a_self a)) valid
  ck "array of maps unique" (decide (stored_a_unique a)) valid
  ck "array of maps membership" (decide (stored_a_member a)) one
  ck "array of maps absence" (decide (stored_a_absent a)) (valid && !one)
  ck "array of maps packing" (decide (stored_a_packing a)) valid
  ck "mapping over maps" (decide (stored_a_transform a)) valid
  ck "filtered out before transform" (decide (stored_a_filtered a)) true
  ck "nested map self" (decide (stored_n_self n)) valid
  ck "nested map inequality" (decide (stored_n_unequal n)) (valid && !one)
  ck "nested map null" (decide (stored_n_packing n)) false
  ck "nested map present" (decide (stored_n_present n)) valid
  ck "root-qualified key equality" (decide (stored_q_self m)) valid
  ck "root-qualified key vs empty" (decide (stored_q_empty m)) valid
  ck "aliased key equality" (decide (stored_i_self m)) valid
  ck "aliased key packing" (decide (stored_i_packed m)) valid
  ck "empty sequence" (decide (empty_in m)) false
  ck "empty sequence negation" (decide (empty_not_in m)) valid
  ck "dynamic empty sequence" (decide (empty_dyn m)) false
  ck "dynamic empty sequence negation" (decide (empty_not_dyn m)) valid
  ck "empty contains" (decide (empty_contains m)) valid
  ck "dynamic empty contains" (decide (empty_contains_dyn m)) valid
  ck "filtered empty sequence" (decide (empty_filter m)) valid
  ck "concatenated empty sequence" (decide (empty_concat m)) valid
  ck "conditional empty sequence" (decide (empty_branch m)) valid
  ck "empty membership compared to false" (decide (empty_eq m)) valid
  ck "empty membership masked" (decide (empty_masked m)) true
  ck "empty map probe" (decide (empty_map m)) true
  ck "non-string map probe" (decide (empty_miss m)) true
  ck "valid literal in empty sequence" (decide (empty_concrete m)) false
  ck "valid literal in empty sequence negated" (decide (empty_concrete_not m)) true
  let p := (m,true)
  let q := (Std.HashMap.ofList [(LiteralKey.unsigned 1,true)],true)
  -- A bad key fails even before the first comparison or after an early duplicate.
  for (xs,distinct) in [(#[p],true), (#[p,p],false), (#[p,(m,false)],true),
      (#[p,q],!one), (#[q,q,p],false)] do
    ck "unique pairs" (decide (pair_unique xs)) (valid && distinct)
    ck "repeated pairs" (decide (pair_repeat xs)) (valid && !distinct)
    ck "unique pairs masked" (decide (pair_masked xs)) true
    ck "dynamic unique pairs" (decide (pair_unique_dyn xs)) (valid && distinct)
    ck "unique pair list" (decide (pair_unique_list xs.toList)) (valid && distinct)
    ck "pair membership" (decide (pair_member xs)) valid
  ck "empty sequence with pair needle" (decide (pair_probe #[p])) valid

open CelCorpus in
private def checkNestedTags (ck : String → Bool → Bool → IO Unit) (k : LiteralKey)
    (valid : Bool) : IO Unit := do
  let m := Std.HashMap.ofList [(k,true)]
  let s := ScalarInput.scalar k
  let a : Sum (Std.HashMap LiteralKey Bool) Bool := .inl m
  let b : CelTest.Keyed LiteralKey := ⟨m⟩
  let bundle : CelTest.Bundle _ := ⟨[none, some b]⟩
  ck "sum singleton" (decide (check_s_unique #[a])) valid
  ck "sum duplicates" (decide (check_s_repeat #[a,a])) valid
  ck "sum with different arms" (decide (check_s_unique #[.inr true,a])) valid
  ck "sum probe" (decide (check_s_probe #[a])) valid
  ck "sum absorbed" (decide (check_s_mask #[a])) true
  ck "sum right payload" (MapKeys.valid (Sum.inr m : Sum Bool _)) valid
  ck "sum packed" (LiteralElement.pack? (some a)).isSome valid
  ck "record singleton" (decide (check_r_unique #[b])) valid
  ck "record duplicates" (decide (check_r_repeat #[b,b])) valid
  ck "record probe" (decide (check_r_probe #[b])) valid
  ck "record absorbed" (decide (check_r_mask #[b])) true
  ck "record in list" (decide (check_b_unique #[bundle])) valid
  ck "nested record probe" (decide (check_b_probe #[bundle])) valid
  ck "key in record" (decide (check_l_probe ⟨[none, some k]⟩)) valid
  ck "scalar in record" (decide (check_g_probe ⟨[some s]⟩)) valid

  -- Iteration validates the whole map before any predicate runs. A
  -- constant body, short circuit or empty filter cannot hide a bad key.
  ck "map self inequality" (decide (check_m_exists m)) false
  ck "map self equality" (decide (check_m_all m)) valid
  ck "map not exists" (decide (check_m_not m)) valid
  ck "map constant predicate" (decide (check_m_trivial m)) valid
  ck "map one key" (decide (check_m_one m)) valid
  ck "filtered keys" (decide (check_m_filter m)) valid
  ck "filtered duplicate" (decide (check_m_repeated m)) false
  ck "discarded key" (decide (check_m_discard m)) valid
  ck "constant transform" (decide (check_m_map m)) valid
  ck "skipped transform" (decide (check_m_skip m)) valid
  ck "absorption inside body" (decide (check_m_inside m)) valid
  ck "absorption outside body" (decide (check_m_mask m)) true
  ck "map in map" (decide (check_n_all (.ofList [("m",m)]))) valid

  ck "raw key singleton" (decide (check_k_unique #[k])) valid
  ck "raw key duplicate" (decide (check_k_repeat #[k,k])) valid
  ck "raw key self" (decide (check_k_self #[k])) valid
  ck "raw key different" (decide (check_k_different #[k])) false
  ck "raw key negation" (decide (check_k_not #[k])) valid
  ck "raw key cross type" (decide (check_k_other #[k,.text "a"])) valid
  ck "raw key membership" (decide (check_k_member #[k])) valid
  ck "raw key absorbed" (decide (check_k_mask #[k])) true
  ck "raw scalar singleton" (decide (check_a_unique #[s])) valid
  ck "raw scalar duplicate" (decide (check_a_repeat #[s,s])) valid
  ck "raw scalar self" (decide (check_a_self #[s])) valid
  ck "raw scalar different" (decide (check_a_different #[s])) false
  ck "raw scalar negation" (decide (check_a_not #[s])) valid
  ck "raw scalar cross type" (decide (check_a_other #[s,.text "a"])) valid
  ck "raw scalar membership" (decide (check_a_member #[s])) valid
  ck "raw scalar absorbed" (decide (check_a_mask #[s])) true
  ck "key/scalar" (CelEq.equal? k s == if valid then some true else none) true
  ck "scalar/key" (CelEq.equal? s k == if valid then some true else none) true
  ck "dynamic key vs string" (decide (dyn_key_text k)) (valid && k != .text "a")
  ck "string vs dynamic scalar" (decide (dyn_scalar_text s)) (valid && k != .text "a")
  ck "packed tags" (LiteralElement.pack? [some s, none]).isSome valid

open CelCorpus in
private def checkTagLimits (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let signed : List Int := [-(2^63)-2, -(2^63)-1, -(2^63), -1, 0, 1, 2, 2^63-1, 2^63, 2^63+1, 2^64+1]
  let unsigned : List Nat := [0, 1, 2, 2^63-1, 2^63, 2^64-1, 2^64, 2^64+1]
  for k in signed.map LiteralKey.signed ++ unsigned.map LiteralKey.unsigned do
    let s := ScalarInput.scalar k
    let .inl n := MapKey.value k | throw (IO.userError "expected numeric test key")
    let u := k matches .unsigned _
    let ok := if u then decide (n < 2^64) else decide (-(2^63) ≤ n ∧ n < 2^63)
    let one := ok && n == 1
    let hit := ok && n == 2^63
    let check := fun label => ck s!"{label} ({if u then "uint" else "int"} {n})"
    checkStoredKey check k ok one hit
    checkNestedTags check k ok
    check "original scalar key" (decide (input_scalar_key s)) ok
    check "original key sum" (decide (input_key_sum k)) one
    check "map scalar" (decide (boundary_g_map s)) ok
    check "map key" (decide (boundary_k_map k)) ok
    check "signed scalar" (decide (boundary_g_signed s)) one
    check "signed key" (decide (boundary_k_signed k)) one
    check "unsigned scalar" (decide (boundary_g_unsigned s)) one
    check "unsigned key" (decide (boundary_k_unsigned k)) one
    check "sub scalar" (decide (boundary_g_sub s)) ok
    check "sub key" (decide (boundary_k_sub k)) ok
    check "mul scalar" (decide (boundary_g_mul s)) (ok && n.natAbs == 1)
    check "mul key" (decide (boundary_k_mul k)) (ok && n.natAbs == 1)
    check "div scalar" (decide (boundary_g_div s)) (ok && n != 0)
    check "div key" (decide (boundary_k_div k)) (ok && n != 0)
    check "mod scalar" (decide (boundary_g_mod s)) (ok && n != 0)
    check "mod key" (decide (boundary_k_mod k)) (ok && n != 0)
    check "neg scalar" (decide (boundary_g_neg s)) (one && !u)
    check "neg key" (decide (boundary_k_neg k)) (one && !u)
    check "cmp scalar" (decide (boundary_g_cmp s)) (ok && n > 0)
    check "cmp key" (decide (boundary_k_cmp k)) (ok && n > 0)
    check "lookup scalar" (decide (boundary_g_lookup s)) hit
    check "lookup key" (decide (boundary_k_lookup k)) hit
    check "index scalar" (decide (boundary_g_index s)) hit
    check "index key" (decide (boundary_k_index k)) hit
    check "int scalar" (decide (boundary_g_int s)) one
    check "int key" (decide (boundary_k_int k)) one
    check "uint scalar" (decide (boundary_g_uint s)) one
    check "uint key" (decide (boundary_k_uint k)) one
    check "double scalar" (decide (boundary_g_double s)) (ok && n > 0)
    check "double key" (decide (boundary_k_double k)) (ok && n > 0)
    check "str scalar" (decide (boundary_g_str s)) one
    check "str key" (decide (boundary_k_str k)) one
    check "zero scalar" (decide (boundary_g_zero s)) (ok && !u)
    check "zero key" (decide (boundary_k_zero k)) (ok && !u)
    check "zeroU scalar" (decide (boundary_g_zeroU s)) (ok && u)
    check "zeroU key" (decide (boundary_k_zeroU k)) (ok && u)
    check "scalar key admissibility" (MapKeyValid.key? s).isSome ok
    check "literal key admissibility" (MapKeyValid.key? k).isSome ok
    check "signed argument" (Argument.get? (β := Int64) k).isSome (ok && !u)
    check "unsigned argument" (Argument.get? (β := UInt64) s).isSome (ok && u)
    check "scalar order" (ScalarOrder.compare? s k).isSome ok
    check "conversion to text" (toStringOk k) ok
    check "checked key conversion" (Conversion.convert? (β := String) k).isSome ok
    check "checked scalar conversion" (Conversion.convert? (β := Float) s).isSome ok
    let zero := if u then LiteralKey.unsigned 0 else .signed 0
    let z := ScalarInput.scalar zero
    for result in [addOk k zero, subOk k zero, mulOk k zero,
                   addOk z s, subOk s z, mulOk z s] do
      check "tagged arithmetic guard" result ok
    for result in [divOk k k, modOk k k, divOk s s, modOk s s] do
      check "tagged divisor guard" result (ok && n != 0)
    for result in [negOk k, negOk s] do
      check "tagged negation guard" result (ok && !u && n != -(2^63))
  let bad := Std.HashMap.ofList [(LiteralKey.signed (2^63), true)]
  ck "invalid stored key cannot alias uint" (HintedLookup.get? bad (LiteralKey.unsigned (2^63))).isNone true
  checkStoredKey ck (.text "x") true false false
  checkStoredKey ck (.flag true) true false false
  checkNestedTags ck (.text "x") true
  checkNestedTags ck (.flag true) true
  ck "sum right singleton" (decide (check_s_unique #[.inr true])) true
  ck "sum right duplicate" (decide (check_s_repeat #[.inr true,.inr true])) true
  ck "sum right probe" (decide (check_s_probe #[.inr true])) true
  ck "empty map iteration" (decide (check_m_all {})) true
  ck "empty key sequence" (decide (check_k_unique #[])) true
  ck "empty scalar sequence" (decide (check_a_unique #[])) true
  ck "valid cross-type inequality" (CelEq.equal? (LiteralKey.signed 1) (Scalar.text "a") == some false) true
  ck "empty pairs unique" (decide (pair_unique #[])) true
  ck "empty pairs repeated" (decide (pair_repeat #[])) false
  ck "empty pair list unique" (decide (pair_unique_list [])) true
  ck "missing needle before empty search" (decide (pair_probe #[])) false
  let good := Std.HashMap.ofList [(LiteralKey.unsigned (2^63),true)]
  ck "storage keeps exact integer identity" (bad[LiteralKey.unsigned (2^63)]? == some true) true
  ck "invalid map before any mismatch" (CelEq.equal? #[good,bad] #[good]).isNone true
  ck "invalid map after another entry" (CelEq.equal? good (bad.insert (.text "x") false)).isNone true
  ck "packing a nested invalid map" (LiteralElement.pack? [some (some bad)]).isNone true
  ck "packing a nested null" (LiteralElement.pack? [some none, some (some good)]).isSome true

open CelCorpus in
private def checkTimeConversion (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Protobuf input durations go through AsDuration before int() in CEL-Go.
  let cases : List (Cel.Duration × Int64) :=
    [(.mk 9223372036 854775806, Int64.maxValue - 1),
     (.mk 9223372036 854775807, Int64.maxValue), (.mk 9223372036 854775808, Int64.maxValue),
     (.mk (-9223372036) (-854775807), Int64.minValue + 1),
     (.mk (-9223372036) (-854775808), Int64.minValue), (.mk (-9223372036) (-854775809), Int64.minValue),
     (.mk 10000000000 0, Int64.maxValue), (.mk (-10000000000) 0, Int64.minValue),
     (.mk 315576000000 999999999, Int64.maxValue), (.mk (-315576000000) (-999999999), Int64.minValue),
     (.mk 1 5, 1000000005), (.mk 0 (-345), -345), (.mk 0 0, 0)]
  for (d,n) in cases do
    ck "duration to nanoseconds" (Conversion.convert? d == some n) true
    ck "duration sign" (decide (carrier_d_negative d)) (n < 0)
    let hi := n == Int64.maxValue
    let lo := n == Int64.minValue
    ck "duration max" (decide (carrier_d_max d)) hi
    ck "duration min" (decide (carrier_d_min d)) lo
    ck "dynamic duration max" (decide (carrier_d_dyn_max d)) hi
    ck "dynamic duration min" (decide (carrier_d_dyn_min d)) lo
    ck "tagged duration max" (decide (carrier_d_tag_max d)) hi
    ck "tagged duration min" (decide (carrier_d_tag_min d)) lo
    -- Duration.Seconds rounds both endpoints and their neighbors to
    -- the same binary64 values. Integer comparisons stay exact.
    let roundsHigh := n ≥ Int64.maxValue - 1
    let roundsLow := n ≤ Int64.minValue + 1
    ck "duration raw seconds never leak" (decide (boundary_d_text d)) false
    ck "duration upper string" (decide (boundary_d_pos d)) roundsHigh
    ck "duration lower string" (decide (boundary_d_neg d)) roundsLow
    ck "dynamic duration string" (decide (boundary_d_dynamic d)) roundsHigh
    ck "tagged duration string" (decide (boundary_d_tagged d)) roundsLow
    ck "adapt duration before formatting" (decide (boundary_d_identity d)) roundsHigh
    ck "duration upper comparison" (decide (boundary_d_upper d)) hi
    ck "duration lower comparison" (decide (boundary_d_lower d)) lo
    ck "duration above maximum" (decide (boundary_d_gt d)) false
    ck "duration below minimum" (decide (boundary_d_lt d)) false
    ck "duration plus one nanosecond" (decide (boundary_d_plus d)) lo
    ck "duration minus one nanosecond" (decide (boundary_d_minus d)) hi
    ck "duration addition defined" (decide (boundary_d_over d)) (!hi)
    ck "duration subtraction defined" (decide (boundary_d_under d)) (!lo)
    let limit := Cel.Duration.mk 9223372036 854775807
    ck "duration unique" (decide (boundary_a_unique #[d, limit])) (!hi)
    ck "duration membership" (decide (boundary_a_member #[d])) hi
    ck "duration sequence equality" (decide (boundary_a_eq #[d])) lo
  for s in [(-62135596800 : Int64), -1, 0, 253402300799] do
    let t := Cel.Timestamp.mk s 999999999
    ck "timestamp uses floor seconds" (decide (carrier_t_epoch t)) (s == -1)
    ck "dynamic earliest second" (decide (carrier_t_early t)) (s == -62135596800)
    ck "tagged latest second" (decide (carrier_t_late t)) (s == 253402300799)
  -- The constructors of Scalar also accept payloads wider than the carriers.
  let oversized : List Scalar := [.duration (10^40), .timestamp (-(10^40)),
    .number (.signed (2^64)), .number (.unsigned (2^64))]
  for tag in oversized do
    ck "out-of-range tag" (Conversion.convert? (β := Int64) tag).isNone true

open CelCorpus in
private def checkBatchDomains (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- No invalid key is stored in the empty map. A populated one fails
  -- before iteration or comparison, including under negation.
  for m in [(∅ : Std.HashMap ByteArray Bool), .ofList [("k".toUTF8, true)]] do
    ck "byte keys map" (decide (byte_keys_map m)) false
    ck "byte keys exists" (decide (byte_keys_exists m)) false
    ck "byte keys negated exists" (decide (byte_keys_none m)) m.isEmpty
    ck "byte keys all" (decide (byte_keys_all m)) m.isEmpty
    ck "byte keys exists one" (decide (byte_keys_one m)) false
    ck "byte keys filter" (decide (byte_keys_filter m)) m.isEmpty
    ck "byte keys equality" (decide (byte_keys_self m)) m.isEmpty
    ck "byte keys inequality" (decide (byte_keys_ne m)) false
    ck "byte keys singleton" (decide (byte_keys_unique m)) m.isEmpty
    ck "byte keys negated unique" (decide (byte_keys_repeat m)) false
    ck "byte keys empty search" (decide (byte_keys_empty m)) m.isEmpty
    ck "byte keys masked" (decide (byte_keys_mask m)) true
    ck "byte keys query miss" (decide (byte_keys_probe m)) m.isEmpty
    ck "byte keys dynamic receiver" (decide (byte_keys_probe_map m)) m.isEmpty
    ck "byte keys query masked" (decide (byte_keys_probe_mask m)) true
    ck "byte keys raw probe" (decide (byte_keys_probe_raw m)) m.isEmpty
    ck "byte keys count" (decide (byte_keys_count m)) false
    ck "byte keys dynamic count" (decide (byte_keys_zero m)) m.isEmpty
    ck "byte keys negated count" (decide (byte_keys_not_zero m)) false
    ck "byte keys nested" (decide (byte_keys_nested (.ofList [("m", m)]))) m.isEmpty
    ck "byte keys vs empty" (decide (byte_keys_eq_empty m)) m.isEmpty
    ck "byte keys reverse inequality" (decide (byte_keys_rev_empty m)) false
    ck "byte keys dynamic empty" (decide (byte_keys_dyn_empty m)) m.isEmpty
    ck "byte keys negated empty" (decide (byte_keys_neg_empty m)) false
    ck "byte keys empty masked" (decide (byte_keys_empty_mask m)) true
    ck "byte keys nested empty" (decide (byte_keys_empty_nested m)) m.isEmpty
    ck "byte keys vs string" (decide (byte_keys_text_ne m)) m.isEmpty
    ck "byte keys equal string" (decide (byte_keys_text_eq m)) false
    ck "string vs byte keys" (decide (byte_keys_rev_ne m)) m.isEmpty
    ck "string equals byte keys" (decide (byte_keys_rev_eq m)) false
    ck "byte keys vs int" (decide (byte_keys_number m)) m.isEmpty
    ck "byte keys vs null" (decide (byte_keys_non_null m)) m.isEmpty
    ck "byte keys masked comparison" (decide (byte_keys_text_mask m)) true

  let bad : Std.HashMap ByteArray Scalar := .ofList [("k".toUTF8, .flag true)]
  for xs in [#[], #[{}], #[{}, {}], #[bad], #[{}, {}, bad]] do
    let valid := xs.all (·.isEmpty)
    ck "byte maps unique" (decide (byte_maps_unique xs)) (valid && xs.size ≤ 1)
    ck "byte maps duplicate" (decide (byte_maps_duplicate xs)) (valid && xs.size > 1)
    ck "byte maps masked" (decide (byte_maps_mask xs)) true
    ck "byte maps equal" (decide (byte_maps_self xs)) valid
    ck "byte maps empty" (decide (byte_maps_all_empty xs)) valid

  let compareText := fun name eq ne revEq revNe same => do
    ck (name ++ " == text") eq same
    ck (name ++ " != text") ne (!same)
    ck ("text == " ++ name) revEq same
    ck ("text != " ++ name) revNe (!same)
  compareText "int" (decide (dyn_i_eq 1)) (decide (dyn_i_ne 1))
    (decide (dyn_i_rev_eq 1)) (decide (dyn_i_rev_ne 1)) false
  compareText "bool" (decide (dyn_b_eq true)) (decide (dyn_b_ne true))
    (decide (dyn_b_rev_eq true)) (decide (dyn_b_rev_ne true)) false
  compareText "float" (decide (dyn_f_eq 1.5)) (decide (dyn_f_ne 1.5))
    (decide (dyn_f_rev_eq 1.5)) (decide (dyn_f_rev_ne 1.5)) false
  for s in ["a", "1"] do
    compareText "string" (decide (dyn_s_eq s)) (decide (dyn_s_ne s))
      (decide (dyn_s_rev_eq s)) (decide (dyn_s_rev_ne s)) (s == "a")
    ck "string vs int" (decide (dyn_string_int s)) true
  ck "dynamic literal equality" (decide (dyn_const_eq 0)) false
  ck "dynamic literal inequality" (decide (dyn_const_ne 0)) true

open CelCorpus in
private def checkOptionalKeys (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  -- Include both a hit and an invalid key. A hit must not hide a bad
  -- entry, regardless of the iteration order.
  let cases : List (List (Option Int64 × Bool)) :=
    [[], [(some 1,true)], [(some 1,false)], [(some 2,true)], [(none,true)],
     [(some 1,true), (none,false)], [(none,true), (some 1,true)]]
  for entries in cases do
    let m := Std.HashMap.ofList entries
    let valid := entries.all (·.1.isSome)
    let present := valid && entries.any (·.1 == some 1)
    let hit := valid && entries.contains (some 1,true)
    ck "optional empty" (decide (opt_key_empty m)) entries.isEmpty
    ck "optional bound keys" (decide (opt_key_all m)) valid
    ck "optional bound key witness" (decide (opt_key_any m)) (valid && !entries.isEmpty)
    ck "optional bound read" (decide (opt_key_read m)) (valid && entries.all (·.2))
    ck "optional signed probe" (decide (opt_key_one m)) present
    ck "optional unsigned probe" (decide (opt_key_uint m)) present
    ck "optional direct probe" (decide (opt_key_direct m)) present
    ck "optional missing probe" (decide (opt_key_absent m)) (valid && !present)
    ck "optional masked probe" (decide (opt_key_mask m)) true
    ck "optional fractional probe" (decide (opt_key_fraction m)) valid
    ck "optional null probe" (decide (opt_key_null m)) false
    ck "optional null miss" (decide (opt_key_not_null m)) valid
    ck "optional index" (decide (opt_key_index m)) hit
    ck "optional unsigned index" (decide (opt_key_unsigned_index m)) hit
    ck "optional negated index" (decide (opt_key_neg_index m)) (present && !hit)
    ck "optional masked index" (decide (opt_key_index_mask m)) true
    ck "optional equality" (decide (opt_key_eq m)) hit
    ck "optional reverse equality" (decide (opt_key_rev m)) hit
    ck "optional inequality" (decide (opt_key_ne m)) (valid && !hit)
    ck "optional singleton" (decide (opt_key_unique m)) valid
    ck "optional mixed maps" (decide (opt_key_pack m)) (valid && !hit)
  for k in [(none : Option (Option Int64)), some none, some (some 1)] do
    let m := Std.HashMap.ofList [(k, true)]
    let valid := k.join.isSome
    ck "nested double probe" (decide (nested_key_one m)) valid
    ck "nested bound key" (decide (nested_key_self m)) valid
    ck "nested reverse equality" (decide (nested_key_rev m)) valid
    ck "nested read" (decide (nested_key_read m)) valid
  for n in [(9007199254740992 : Int64), 9007199254740993] do
    ck "nested exact numeric key" (decide (nested_key_exact (.ofList [(some (some n),true)])))
      (n == 9007199254740992)
  let high := Std.HashMap.ofList [(some (4294967295 : UInt32), true)]
  ck "optional uint32 max" (decide (uint_key_max high)) true
  ck "optional signed miss" (decide (uint_key_negative high)) true
  ck "optional false key" (decide (flag_key_probe (.ofList [(some false,true)]))) true
  for k in [none, some "x", some "y"] do
    let m := Std.HashMap.ofList [(k, (none : Option Bool))]
    ck "present null value" (decide (string_key_has m)) (k == some "x")
    ck "missing optional string" (decide (string_key_missing m)) (k == some "y")
    ck "read null value" (decide (string_key_null m)) (k == some "x")
    ck "query null value" (decide (string_key_present m)) (k == some "x")
  for k in [LiteralKey.signed 1, .unsigned 1, .signed (2^63), .unsigned (2^64)] do
    let m := Std.HashMap.ofList [(some k, true)]
    let valid := k == .unsigned 1
    ck "optional tag index" (decide (tag_key_get m)) valid
    ck "optional tag iteration" (decide (tag_key_all m)) valid
    ck "optional tag inequality" (decide (tag_key_ne m)) valid

open CelCorpus in
private def checkFieldPresence (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let check := fun (label : String) (want : Option Bool) (yes no masked : Bool) => do
    ck (label ++ " present") yes (want == some true)
    ck (label ++ " absent") no (want == some false)
    ck (label ++ " masked") masked true
  let cases : List (Option (Std.HashMap (Option String) Bool) × Option Bool) := [
    (none, some false), (some {}, some false),
    (some (.ofList [(some "x",false)]), some true),
    (some (.ofList [(some "y",true)]), some false),
    (some (.ofList [(none,true)]), none),
    (some (.ofList [(some "x",true), (none,false)]), none),
    (some (.ofList [(none,false), (some "x",true)]), none)]
  for (m,want) in cases do
    check "wrapped map" want (decide (wrapped_key_has m)) (decide (wrapped_key_miss m))
      (decide (wrapped_key_mask m))
    ck "wrapped equality" (decide (wrapped_key_absent m)) (want == some false)
    ck "wrapped definedness" (decide (wrapped_key_test m)) want.isSome
    check "nested map" want (decide (nested_wrapper_has (some m))) (decide (nested_wrapper_miss (some m)))
      (decide (nested_wrapper_mask (some m)))
    ck "wrapped presence vs null" (decide (wrapped_key_defined m)) want.isSome
    ck "presence on checked Bool" (decide (outer_wrapped m)) want.isSome
    ck "masked nested presence" (decide (outer_wrapped_mask m)) true
    ck "nested presence vs false" (decide (outer_wrapped_valid m)) want.isSome
    ck "nested presence vs null" (decide (nested_wrapper_defined (some m))) want.isSome
    let wrapped := (m,false)
    check "optional hinted field" want (decide (wrapped_hint_has wrapped))
      (decide (wrapped_hint_miss wrapped)) (decide (wrapped_hint_mask wrapped))
    let some map := m | continue
    let p := (map,false)
    ck "nested projected presence" (decide (outer_projected p)) want.isSome
    ck "nested hinted presence" (decide (outer_hinted p)) want.isSome
    ck "nested hinted masked" (decide (outer_hinted_mask p)) true
    check "projected map" want (decide (projected_key_has p)) (decide (projected_key_miss p))
      (decide (projected_key_mask p))
    check "value hint" want (decide (hinted_key_has p)) (decide (hinted_key_miss p))
      (decide (hinted_key_mask p))
    check "key and value hints" want (decide (declared_key_has p)) (decide (declared_key_miss p))
      (decide (declared_key_mask p))
  for b in [false,true] do
    ck "presence after out-of-bounds index" (decide (outer_index b)) false
    ck "masked invalid index" (decide (outer_index_mask b)) true
    ck "presence after valid index" (decide (outer_index_ok b)) true
    ck "signed literal presence" (decide (outer_signed b)) true
    ck "unsigned literal presence" (decide (outer_unsigned b)) true
    ck "negative literal presence" (decide (outer_negative b)) true
    ck "missing literal field masked" (decide (outer_read b)) true
  let tags : List (Std.HashMap LiteralKey Bool × Option Bool) := [
    ({},some false), (.ofList [(.text "x",true)], some true),
    (.ofList [(.text "y",true)], some false),
    (.ofList [(.signed (2^63),true)], none),
    (.ofList [(.text "x",true), (.signed (2^63),false)], none),
    (.ofList [(.unsigned (2^64),true), (.text "x",true)], none)]
  for (m,want) in tags do
    check "tagged map" want (decide (tagged_key_has m)) (decide (tagged_key_miss m))
      (decide (tagged_key_mask m))
    ck "tagged lookup" (decide (tagged_key_read m)) (want == some true)
    ck "tagged membership" (decide (tagged_key_probe m)) (want == some true)
    ck "negated tagged membership" (decide (tagged_key_missing m)) (want == some false)
    ck "null probe checks stored keys" (decide (tagged_key_unrelated m)) want.isSome
  for c in [({} : CelTest.Child), {v := none, has_v := true}, {v := some ""}] do
    ck "inherited presence" (decide (inherited_has c)) c.v.isSome
    ck "inherited absence" (decide (inherited_miss c)) c.v.isNone
    ck "inherited value" (decide (inherited_value c)) (c.v == some "present")
    ck "inherited null" (decide (inherited_nil c)) c.v.isNone
  for v in [none, some "", some "unrelated"] do
    let r : CelTest.AccessorCollision := {v, vD := "unrelated", has_v := v.isNone, w := v}
    ck "sibling presence" (decide (clash_has r)) v.isSome
    ck "negated sibling presence" (decide (clash_miss r)) v.isNone
    ck "sibling null" (decide (clash_null r)) v.isNone
    ck "sibling value" (decide (clash_value r)) (v == some "unrelated")
    ck "plain presence" (decide (clash_plain r)) v.isSome
    ck "direct sibling reads" (decide (clash_sibling r)) v.isNone
    ck "hinted presence" (decide (clash_hint r)) v.isSome
    ck "hinted null" (decide (clash_hint_null r)) v.isNone
    ck "wrong receiver" (decide (clash_receiver r)) v.isSome
    ck "wrong return type" (decide (clash_result r)) v.isNone
    ck "unrelated methods" (decide (clash_arm r)) false

open CelCorpus in
private def checkAliasLookups (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for entries in [[], [("a",true)], [("a",false)], [("q",true)]] do
    let m := Std.HashMap.ofList entries
    let str : Std.HashMap (CelTest.KeyAlias String) Bool := .ofList entries
    let strRec := CelTest.Keyed.mk str
    let hit := m.contains "a"
    let miss := !hit
    let value := m["a"]?.getD false
    ck "alias rec string in" (decide (alias_rec_string_in strRec)) hit
    ck "alias rec string miss" (decide (alias_rec_string_miss strRec)) miss
    ck "alias rec string has" (decide (alias_rec_string_has strRec)) hit
    ck "alias rec string absent" (decide (alias_rec_string_absent strRec)) miss
    ck "alias rec string read" (decide (alias_rec_string_read strRec)) value
    ck "alias rec string neg" (decide (alias_rec_string_neg strRec)) (hit && !value)
    ck "alias rec string select" (decide (alias_rec_string_select strRec)) value
    ck "alias rec string agree" (decide (alias_rec_string_agree strRec)) false
    ck "alias rec string mask" (decide (alias_rec_string_mask strRec)) true
    ck "alias map string in" (decide (alias_map_string_in str)) hit
    ck "alias map string miss" (decide (alias_map_string_miss str)) miss
    ck "alias map string has" (decide (alias_map_string_has str)) hit
    ck "alias map string absent" (decide (alias_map_string_absent str)) miss
    ck "alias map string read" (decide (alias_map_string_read str)) value
    ck "alias map string neg" (decide (alias_map_string_neg str)) (hit && !value)
    ck "alias map string select" (decide (alias_map_string_select str)) value
    ck "alias map string agree" (decide (alias_map_string_agree str)) false
    ck "alias map string mask" (decide (alias_map_string_mask str)) true
  let a := LiteralKey.text "a"
  let bad := LiteralKey.signed (2^63)
  let overflow := LiteralKey.unsigned (2^64)
  for (entries, valid) in [([],true), ([(a,true)],true), ([(a,false)],true),
      ([(.text "q",true)],true), ([(.signed 1,true)],true), ([(.unsigned 1,true)],true),
      ([(bad,true)],false), ([(overflow,true)],false),
      ([(a,true),(bad,false)],false), ([(overflow,false),(a,true)],false)] do
    let m := Std.HashMap.ofList entries
    let tag : Std.HashMap (CelTest.KeyAlias LiteralKey) Bool := .ofList entries
    let tagRec := CelTest.Keyed.mk tag
    let hit := valid && m.contains a
    let miss := valid && !m.contains a
    let value := valid && m[a]?.getD false
    let numeric := valid && m.contains (.signed 1)
    ck "alias rec tag in" (decide (alias_rec_tag_in tagRec)) hit
    ck "alias rec tag miss" (decide (alias_rec_tag_miss tagRec)) miss
    ck "alias rec tag has" (decide (alias_rec_tag_has tagRec)) hit
    ck "alias rec tag absent" (decide (alias_rec_tag_absent tagRec)) miss
    ck "alias rec tag read" (decide (alias_rec_tag_read tagRec)) value
    ck "alias rec tag neg" (decide (alias_rec_tag_neg tagRec)) (hit && !value)
    ck "alias rec tag select" (decide (alias_rec_tag_select tagRec)) value
    ck "alias rec tag agree" (decide (alias_rec_tag_agree tagRec)) false
    ck "alias rec tag mask" (decide (alias_rec_tag_mask tagRec)) true
    ck "alias map tag in" (decide (alias_map_tag_in tag)) hit
    ck "alias map tag miss" (decide (alias_map_tag_miss tag)) miss
    ck "alias map tag has" (decide (alias_map_tag_has tag)) hit
    ck "alias map tag absent" (decide (alias_map_tag_absent tag)) miss
    ck "alias map tag read" (decide (alias_map_tag_read tag)) value
    ck "alias map tag neg" (decide (alias_map_tag_neg tag)) (hit && !value)
    ck "alias map tag select" (decide (alias_map_tag_select tag)) value
    ck "alias map tag agree" (decide (alias_map_tag_agree tag)) false
    ck "alias map tag mask" (decide (alias_map_tag_mask tag)) true
    ck "alias tag loop" (decide (alias_tag_loop tag)) valid
    ck "alias tag key" (decide (alias_tag_key tag)) numeric
    ck "alias tag index" (decide (alias_tag_index tag)) numeric
    ck "alias tag bad query" (decide (alias_tag_bad_query tag)) valid

section
open CelCorpus

-- Generated predicates on ordinary def aliases must compute the same
-- checked result as the underlying storage for every input.
example (x : Option String) : def_opt_str_null x ↔
    CelEq.equal? x Cel.Source.Compiler.NullValue.null = some true := Iff.rfl

example (xs : Array String) : def_strs_empty xs ↔ EmptyMatch.test? xs false = some true := Iff.rfl

example (m : Option (Std.HashMap LiteralKey Bool)) :
    (def_opt_keys_empty m ↔ EmptyMatch.test? m true = some true) ∧
    (def_opt_keys_ne m ↔ EmptyMatch.test? m true = some false) ∧
    (def_opt_keys_null m ↔ CelEq.equal? m Cel.Source.Compiler.NullValue.null = some true) ∧
    (def_opt_keys_live m ↔ CelEq.equal? m Cel.Source.Compiler.NullValue.null = some false) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

private def checkAliasComparisons (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let good : Std.HashMap LiteralKey Bool := .ofList [(.text "x",true)]
  let bad : Std.HashMap LiteralKey Bool := .ofList [(.signed (2^63),true)]
  let overflow : Std.HashMap LiteralKey Bool := .ofList [(.unsigned (2^64),false)]
  -- Both comparison polarities fail on malformed input, even under negation.
  for (m, valid) in [({},true),(good,true),(bad,false),(overflow,false)] do
    let env := CelTest.KeyEnvelope.mk m
    let xs : Array (CelTest.Keys LiteralKey) := #[m]
    let empty := m.isEmpty
    let nonempty := valid && !empty
    ck "env keys empty" (decide (env_keys_empty env)) empty
    ck "env keys ne" (decide (env_keys_ne env)) nonempty
    ck "env keys rev" (decide (env_keys_rev env)) nonempty
    ck "env keys rev eq" (decide (env_keys_rev_eq env)) empty
    ck "env keys dyn" (decide (env_keys_dyn env)) nonempty
    ck "env keys dyn eq" (decide (env_keys_dyn_eq env)) empty
    ck "env keys list" (decide (env_keys_list env)) false
    ck "env keys not list" (decide (env_keys_not_list env)) valid
    ck "env keys null" (decide (env_keys_null env)) false
    ck "env keys live" (decide (env_keys_live env)) valid
    ck "env keys neg" (decide (env_keys_neg env)) nonempty
    ck "env keys mask" (decide (env_keys_mask env)) true
    ck "def keys empty" (decide (def_keys_empty m)) empty
    ck "def keys ne" (decide (def_keys_ne m)) nonempty
    ck "def keys rev" (decide (def_keys_rev m)) nonempty
    ck "def keys dyn" (decide (def_keys_dyn m)) empty
    ck "def keys list" (decide (def_keys_list m)) false
    ck "def keys not list" (decide (def_keys_not_list m)) valid
    ck "def keys null" (decide (def_keys_null m)) false
    ck "def keys live" (decide (def_keys_live m)) valid
    ck "array keys empty" (decide (array_keys_empty xs)) empty
    ck "array keys ne" (decide (array_keys_ne xs)) nonempty
    ck "array keys all" (decide (array_keys_all xs)) nonempty
    ck "array keys exists" (decide (array_keys_exists xs)) empty
  for (opt, valid) in [(none,true),(some {},true),(some good,true),(some bad,false),(some overflow,false)] do
    let bundle : CelTest.Bundle (CelTest.Keys LiteralKey) := ⟨[opt]⟩
    let empty := opt.any (·.isEmpty)
    let different := valid && !empty
    let absent := opt.isNone
    let present := valid && opt.isSome
    ck "bundle keys empty" (decide (bundle_keys_empty bundle)) empty
    ck "bundle keys ne" (decide (bundle_keys_ne bundle)) different
    ck "bundle keys rev" (decide (bundle_keys_rev bundle)) empty
    ck "bundle keys null" (decide (bundle_keys_null bundle)) absent
    ck "bundle keys live" (decide (bundle_keys_live bundle)) present
    ck "bundle keys neg" (decide (bundle_keys_neg bundle)) absent
    ck "bundle keys mask" (decide (bundle_keys_mask bundle)) true
    ck "def opt keys empty" (decide (def_opt_keys_empty opt)) empty
    ck "def opt keys ne" (decide (def_opt_keys_ne opt)) different
    ck "def opt keys rev" (decide (def_opt_keys_rev opt)) different
    ck "def opt keys dyn" (decide (def_opt_keys_dyn opt)) empty
    ck "def opt keys list" (decide (def_opt_keys_list opt)) valid
    ck "def opt keys null" (decide (def_opt_keys_null opt)) absent
    ck "def opt keys live" (decide (def_opt_keys_live opt)) present
    ck "def opt keys rev null" (decide (def_opt_keys_rev_null opt)) absent
    ck "def opt keys dyn live" (decide (def_opt_keys_dyn_live opt)) present
    ck "def opt keys neg" (decide (def_opt_keys_neg opt)) empty
    ck "def opt keys mask" (decide (def_opt_keys_mask opt)) true
  ck "missing bundle index" (decide (bundle_keys_ne ⟨[]⟩)) false
  ck "missing bundle index mask" (decide (bundle_keys_mask ⟨[]⟩)) true
  for f in [none,some "",some "x"] do
    let absent := f.isNone
    let matchX := f == some "x"
    ck "def opt str null" (decide (def_opt_str_null f)) absent
    ck "def opt str live" (decide (def_opt_str_live f)) (!absent)
    for g in [#[],#["x"]] do
      let r : CelTest.AliasFields := ⟨f,g⟩
      let empty := g.isEmpty
      ck "ordinary def null" (decide (ordinary_def_null r)) absent
      ck "ordinary def live" (decide (ordinary_def_live r)) (!absent)
      ck "ordinary def rev null" (decide (ordinary_def_rev_null r)) absent
      ck "ordinary def empty" (decide (ordinary_def_empty r)) empty
      ck "ordinary def ne" (decide (ordinary_def_ne r)) (!empty)
      ck "ordinary def rev" (decide (ordinary_def_rev r)) (!empty)
      ck "ordinary def map" (decide (ordinary_def_map r)) false
      ck "ordinary def not map" (decide (ordinary_def_not_map r)) true
      ck "ordinary def probe" (decide (ordinary_def_probe r)) matchX
      ck "ordinary def value" (decide (ordinary_def_value r)) matchX
      ck "ordinary def packed" (decide (ordinary_def_packed r)) absent
      ck "def strs empty" (decide (def_strs_empty g)) empty
      ck "def strs ne" (decide (def_strs_ne g)) (!empty)
      ck "def strs map" (decide (def_strs_map g)) false
      ck "def strs not map" (decide (def_strs_not_map g)) true
  for gs in ([none,some #[],some #["x"]] : List (Option (Array String))) do
    let absent := gs.isNone
    let empty := gs.any (·.isEmpty)
    ck "def maybe strs empty" (decide (def_maybe_strs_empty gs)) empty
    ck "def maybe strs ne" (decide (def_maybe_strs_ne gs)) (!empty)
    ck "def maybe strs null" (decide (def_maybe_strs_null gs)) absent
    ck "def maybe strs live" (decide (def_maybe_strs_live gs)) (!absent)
  -- CEL null has one identity even with different depths of optional storage.
  let values : List (Option (Option String)) := [none,some none,some (some ""),some (some "x")]
  for a in values do
    for b in values do
      let ns : Array CelTest.NestedStr := #[a,b]
      let same := a.join == b.join
      let hasNull := a.join.isNone || b.join.isNone
      ck "def nested str eq" (decide (def_nested_str_eq ns)) same
      ck "def nested str ne" (decide (def_nested_str_ne ns)) (!same)
      ck "def nested str unique" (decide (def_nested_str_unique ns)) (!same)
      ck "def nested str contains" (decide (def_nested_str_contains ns)) hasNull

end

-- Check each discovery path in its own scope, independent of alias
-- instances registered for earlier rows of the generated batch.
section
cel_map_keys% CelTest.NodeI
example (n : CelTest.NodeI) : MapKeys.valid n = n.valid := rfl
example (s : Option String) : IsNull.test (show CelTest.OptStr from s) = IsNull.test s := rfl
example (xs : Array String) : EmptyMatch.test (show CelTest.Strs from xs) false = xs.isEmpty := rfl
end

section
cel_map_keys% CelTest.FixedI
example (r : CelTest.FixedI) : MapKeys.valid r = true := rfl
example (s : Option String) : KeyProbe.value? (show CelTest.OptStr from s) = KeyProbe.value? s := rfl
example (xs : Array String) : EmptyMatch.test (show CelTest.Strs from xs) false = xs.isEmpty := rfl
end

section
private inductive Labelled where
  | missing
  | fields (label : CelTest.OptStr) (tags : CelTest.Strs)
private instance : MapKeys Labelled := ⟨none⟩
cel_map_keys% Labelled
example (s : Option String) : IsNull.test (show CelTest.OptStr from s) = IsNull.test s := rfl
example (xs : Array String) : EmptyMatch.test (show CelTest.Strs from xs) false = xs.isEmpty := rfl
end

open CelCorpus in
private def checkAliasProbes (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  for label in [none, some "x", some "y", some ""] do
    let hit := label == some "x"
    for tags in [#[], #["x"]] do
      let node : CelTest.NodeI := { label, tags }
      let fixed : CelTest.FixedI := ⟨label, tags⟩
      ck "node label null" (decide (node_alias_null node)) label.isNone
      ck "node label live" (decide (node_alias_live node)) label.isSome
      ck "node tags empty" (decide (node_alias_empty node)) tags.isEmpty
      ck "node tags nonempty" (decide (node_alias_nonempty node)) (!tags.isEmpty)
      ck "node label hit" (decide (node_alias_hit node)) hit
      ck "node label miss" (decide (node_alias_miss node)) (!hit)
      ck "fixed label null" (decide (fixed_alias_null fixed)) label.isNone
      ck "fixed label live" (decide (fixed_alias_live fixed)) label.isSome
      ck "fixed tags empty" (decide (fixed_alias_empty fixed)) tags.isEmpty
      ck "fixed tags nonempty" (decide (fixed_alias_nonempty fixed)) (!tags.isEmpty)
      ck "fixed label hit" (decide (fixed_alias_hit fixed)) hit
      ck "fixed label miss" (decide (fixed_alias_miss fixed)) (!hit)
    for value in [false, true] do
      let pair := (Std.HashMap.ofList [("x", value)], label)
      ck "alias probe hit" (decide (probe_pair_hit pair)) hit
      ck "alias probe miss" (decide (probe_pair_miss pair)) (!hit)
      ck "alias read" (decide (probe_pair_read pair)) (hit && value)
      ck "alias read negated" (decide (probe_pair_read_not pair)) (hit && !value)
    ck "plain optional hit" (decide (probe_str_hit label)) hit
    ck "plain optional miss" (decide (probe_str_miss label)) (!hit)
    ck "aliased optional hit" (decide (probe_alias_hit label)) hit
    ck "aliased optional miss" (decide (probe_alias_miss label)) (!hit)
    ck "aliased optional read" (decide (probe_alias_read label)) hit
  for label in ([none, some none, some (some "x"), some (some "y")] : List (Option (Option String))) do
    let hit := label.join == some "x"
    let bundle : CelTest.Bundle CelTest.OptStr := ⟨[label]⟩
    ck "nested optional hit" (decide (probe_opt_hit label)) hit
    ck "nested optional miss" (decide (probe_opt_miss label)) (!hit)
    ck "nested optional read" (decide (probe_opt_read label)) hit
    ck "nested alias hit" (decide (probe_nested_hit label)) hit
    ck "nested alias miss" (decide (probe_nested_miss label)) (!hit)
    ck "nested alias read" (decide (probe_nested_read label)) hit
    ck "indexed alias hit" (decide (probe_bundle_hit bundle)) hit
    ck "indexed alias miss" (decide (probe_bundle_miss bundle)) (!hit)
  ck "missing probe index" (decide (probe_bundle_miss ⟨[]⟩)) false
  ck "masked probe index" (decide (probe_bundle_mask ⟨[]⟩)) true
  for i in [none, some (5 : Int32), some (-5), some Int32.minValue, some Int32.maxValue] do
    let hit := i == some 5
    ck "int alias hit" (decide (probe_i32_hit i)) hit
    ck "int alias miss" (decide (probe_i32_miss i)) (!hit)
    ck "int alias unsigned" (decide (probe_i32_unsigned i)) hit
    ck "int alias read" (decide (probe_i32_read i)) hit
  let node : CelTest.NodeI := { label := none, tags := #[] }
  -- Signed overflow has the same storage identity as a valid unsigned key.
  for (key,valid,hit,high) in [
      (none,true,false,false), (some (LiteralKey.text "5"),true,false,false),
      (some (.signed 5),true,true,false), (some (.unsigned 5),true,true,false),
      (some (.unsigned (2^63)),true,false,true), (some (.signed (2^63)),false,false,false),
      (some (.signed (-(2^63)-1)),false,false,false), (some (.unsigned (2^64)),false,false,false)] do
    let child := {node with attrs := .ofList (key.toList.map (·,true))}
    let root := {node with kids := [node, child]}
    ck "recursive validation" (decide (node_alias_valid root)) valid
    ck "recursive validation negated" (decide (node_alias_negated root)) valid
    ck "recursive validation masked" (decide (node_alias_mask root)) true
    ck "key probe hit" (decide (probe_key_hit key)) hit
    ck "key probe miss" (decide (probe_key_miss key)) (valid && !hit)
    ck "key probe high" (decide (probe_key_large key)) high
    ck "key probe high miss" (decide (probe_key_absent key)) (valid && !high)
    ck "key probe empty" (decide (probe_key_empty key)) valid
    ck "key probe masked" (decide (probe_key_mask key)) true
    ck "key probe read" (decide (probe_key_read key)) hit
    ck "key probe read negated" (decide (probe_key_read_not key)) false
    ck "deep key probe hit" (decide (probe_deep_hit (some key))) hit
    ck "deep key probe miss" (decide (probe_deep_miss (some key))) (valid && !hit)
  ck "deep key probe absent" (decide (probe_deep_miss none)) true
  for (tag,valid,hit) in [(none,true,false), (some Scalar.null,true,false),
      (some (.number (Numeric.ofFloat 5)),true,true), (some (.number (Numeric.ofFloat 5.5)),true,false),
      (some (.number (.unsigned (2^64))),false,false), (some (.number (.signed (2^63))),false,false)] do
    ck "tag probe hit" (decide (probe_tag_hit tag)) hit
    ck "tag probe miss" (decide (probe_tag_miss tag)) (valid && !hit)
    ck "tag probe empty" (decide (probe_tag_empty tag)) valid
    ck "tag probe masked" (decide (probe_tag_mask tag)) true

open CelCorpus in
private def checkDeepMaps (ck : String → Bool → Bool → IO Unit) : IO Unit := do
  let good : Std.HashMap LiteralKey Bool := .ofList [(.unsigned (2^63),true)]
  let bad : Std.HashMap LiteralKey Bool := .ofList [(.signed (2^63),true)]
  let overflow : Std.HashMap LiteralKey Bool := .ofList [(.unsigned (2^64),false)]
  -- A matching entry cannot hide a malformed sibling, in either order.
  let cases := [([],true), ([("a",good)],true), ([("x",good)],true),
    ([("q",good)],true), ([("a",bad)],false), ([("q",overflow)],false),
    ([("a",good),("q",bad)],false), ([("q",overflow),("x",good)],false)]
  for (entries, valid) in cases do
    let m := Std.HashMap.ofList entries
    let r := m.map fun _ v => CelTest.Keyed.mk v
    let o := Std.HashMap.ofList (entries.map fun (k,v) => (some k,v))
    let t := Std.HashMap.ofList (entries.map fun (k,v) => (LiteralKey.text k,v))
    let one := valid && m.size == 1
    let hit := valid && m.contains "a"
    let other := valid && m.contains "x"
    let miss := valid && !m.contains "x"
    ck "deep rec size" (decide (deep_rec_size r)) one
    ck "deep rec dynsize" (decide (deep_rec_dynsize r)) one
    ck "deep rec ifsize" (decide (deep_rec_ifsize r)) one
    ck "deep rec in" (decide (deep_rec_in r)) hit
    ck "deep rec dynin" (decide (deep_rec_dynin r)) hit
    ck "deep rec probe" (decide (deep_rec_probe r)) other
    ck "deep rec miss" (decide (deep_rec_miss r)) miss
    ck "deep rec arm" (decide (deep_rec_arm r)) miss
    ck "deep rec has" (decide (deep_rec_has r)) hit
    ck "deep rec absent" (decide (deep_rec_absent r)) miss
    ck "deep rec self" (decide (deep_rec_self r)) valid
    ck "deep rec not size" (decide (deep_rec_not_size r)) (valid && !one)
    ck "deep rec mask" (decide (deep_rec_mask r)) true
    ck "deep map size" (decide (deep_map_size m)) one
    ck "deep map dynsize" (decide (deep_map_dynsize m)) one
    ck "deep map ifsize" (decide (deep_map_ifsize m)) one
    ck "deep map in" (decide (deep_map_in m)) hit
    ck "deep map dynin" (decide (deep_map_dynin m)) hit
    ck "deep map probe" (decide (deep_map_probe m)) other
    ck "deep map miss" (decide (deep_map_miss m)) miss
    ck "deep map arm" (decide (deep_map_arm m)) miss
    ck "deep map has" (decide (deep_map_has m)) hit
    ck "deep map absent" (decide (deep_map_absent m)) miss
    ck "deep map self" (decide (deep_map_self m)) valid
    ck "deep map mask" (decide (deep_map_mask m)) true
    ck "deep opt size" (decide (deep_opt_size o)) one
    ck "deep opt dynsize" (decide (deep_opt_dynsize o)) one
    ck "deep opt ifsize" (decide (deep_opt_ifsize o)) one
    ck "deep opt in" (decide (deep_opt_in o)) hit
    ck "deep opt dynin" (decide (deep_opt_dynin o)) hit
    ck "deep opt probe" (decide (deep_opt_probe o)) other
    ck "deep opt miss" (decide (deep_opt_miss o)) miss
    ck "deep opt arm" (decide (deep_opt_arm o)) miss
    ck "deep opt has" (decide (deep_opt_has o)) hit
    ck "deep opt absent" (decide (deep_opt_absent o)) miss
    ck "deep opt self" (decide (deep_opt_self o)) valid
    ck "deep opt mask" (decide (deep_opt_mask o)) true
    ck "deep tag size" (decide (deep_tag_size t)) one
    ck "deep tag dynsize" (decide (deep_tag_dynsize t)) one
    ck "deep tag ifsize" (decide (deep_tag_ifsize t)) one
    ck "deep tag in" (decide (deep_tag_in t)) hit
    ck "deep tag dynin" (decide (deep_tag_dynin t)) hit
    ck "deep tag probe" (decide (deep_tag_probe t)) other
    ck "deep tag miss" (decide (deep_tag_miss t)) miss
    ck "deep tag arm" (decide (deep_tag_arm t)) miss
    ck "deep tag has" (decide (deep_tag_has t)) hit
    ck "deep tag absent" (decide (deep_tag_absent t)) miss
    ck "deep tag self" (decide (deep_tag_self t)) valid
    ck "deep tag mask" (decide (deep_tag_mask t)) true
    let numbers := entries.map fun (k,v) => ((if k == "a" then 1 else 2 : Int64), v)
    let nm := Std.HashMap.ofList numbers
    let nr := nm.map fun _ v => CelTest.Keyed.mk v
    ck "read sr index" (decide (read_sr_index r)) hit
    ck "read sr dyn" (decide (read_sr_dyn r)) hit
    ck "read sr probe" (decide (read_sr_probe r)) hit
    ck "read sr select" (decide (read_sr_select r)) hit
    ck "read sr field" (decide (read_sr_field r)) hit
    ck "read sr neg" (decide (read_sr_neg r)) false
    ck "read sr mask" (decide (read_sr_mask r)) true
    ck "read sm index" (decide (read_sm_index m)) hit
    ck "read sm dyn" (decide (read_sm_dyn m)) hit
    ck "read sm probe" (decide (read_sm_probe m)) hit
    ck "read sm select" (decide (read_sm_select m)) hit
    ck "read sm field" (decide (read_sm_field m)) hit
    ck "read sm neg" (decide (read_sm_neg m)) false
    ck "read sm mask" (decide (read_sm_mask m)) true
    ck "read ir index" (decide (read_ir_index nr)) hit
    ck "read ir dyn" (decide (read_ir_dyn nr)) hit
    ck "read ir probe" (decide (read_ir_probe nr)) hit
    ck "read ir uint" (decide (read_ir_uint nr)) hit
    ck "read ir neg" (decide (read_ir_neg nr)) false
    ck "read ir mask" (decide (read_ir_mask nr)) true
    ck "read im index" (decide (read_im_index nm)) hit
    ck "read im dyn" (decide (read_im_dyn nm)) hit
    ck "read im probe" (decide (read_im_probe nm)) hit
    ck "read im uint" (decide (read_im_uint nm)) hit
    ck "read im neg" (decide (read_im_neg nm)) false
    ck "read im mask" (decide (read_im_mask nm)) true
  let choices : List (CelTest.Choice (Std.HashMap LiteralKey Bool) × Bool) :=
    [(.n,true), (.m {},true), (.m good,true), (.m bad,false), (.m overflow,false),
     (.pair good good,true), (.pair bad good,false), (.pair good overflow,false)]
  for (item,valid) in choices do
    ck "choice map eq" (decide (choice_map_eq item)) valid
    ck "choice map ne" (decide (choice_map_ne item)) false
    ck "choice map neg" (decide (choice_map_neg item)) false
    ck "choice map unique" (decide (choice_map_unique item)) valid
    ck "choice map mask" (decide (choice_map_mask item)) true
  ck "absent aliased key" (decide (key_alias_option ⟨.ofList [(none,true)]⟩)) false

open CelCorpus in
def main : IO Unit := do
  let bad ← IO.mkRef ([] : List String)
  let ck := failures bad
  checkIterations ck
  checkSparse ck
  checkHintedCollections ck
  checkOperands ck
  checkNested ck
  checkConversions ck
  checkMembership ck
  checkSiblings ck
  checkOverloads ck
  checkSearch ck
  checkNullGuards ck
  checkReceiverDomains ck
  checkLinkedArithmetic ck
  checkPropositionValues ck
  checkKeyDomains ck
  checkCollectionKinds ck
  checkDynamicPairs ck
  checkEnumSequences ck
  checkDynamicFields ck
  checkUntypedKeys ck
  checkRowEquality ck
  checkMixedEquality ck
  checkIndependentOperands ck
  checkProjectionEvidence ck
  checkLiteralKeys ck
  checkKeyOverloads ck
  checkTaggedScalars ck
  checkMixedSiblings ck
  checkBatchInputs ck
  checkWrappedNulls ck
  checkUnhintedWidths ck
  checkUnhintedProbes ck
  checkProbeDomains ck
  checkNullableEquality ck
  checkOptionalArithmetic ck
  checkReceiverFields ck
  checkProductEquality ck
  checkOptionalMaps ck
  checkOptionalSequences ck
  checkOptionalScalars ck
  checkBatchFields ck
  checkNullElements ck
  checkHintedPresence ck
  checkHintedOperators ck
  checkCollectionStorage ck
  checkBooleanStorage ck
  checkLiteralStorage ck
  checkOptionalBranches ck
  checkOptionalAppend ck
  checkOptionalEnums ck
  checkLoweredStorage ck
  checkMixedLiterals ck
  checkTimeConversion ck
  checkDynamicSiblings ck
  checkTagLimits ck
  checkBatchDomains ck
  checkOptionalKeys ck
  checkFieldPresence ck
  checkAliasLookups ck
  checkAliasComparisons ck
  checkAliasProbes ck
  checkDeepMaps ck

  -- Run the CLI-generated predicates with both positive and negative inputs.
  for expected in [true, false] do
    let n : Int64 := if expected then 1 else 0
    let item : CelTest.Line := ⟨n.toInt32, !expected⟩
    let cart : CelTest.Cart := ⟨#[item], .ofList [("k", item)], #[.ofList [("k", item)]]⟩
    let tags : Std.HashMap String String := .ofList [(if expected then "k" else "other", "ok")]
    ck "same key and value type" (decide (same_map (tags, false))) expected
    ck "same type key presence" (decide (same_map_has (tags, false))) expected
    ck "absent key under inequality" (decide (same_map_ne (tags, false))) false
    ck "map value dot hint" (decide (sparse_map cart)) expected
    ck "present key under negation" (decide (sparse_map_not cart)) (!expected)
    let byKey := if expected then cart else {cart with by_name := {}}
    ck "map key presence hint" (decide (sparse_map_has byKey)) expected
    ck "absent key under negation" (decide (sparse_map_not byKey)) false
    let signed : Array Int32 := #[if expected then -1 else 0]
    let unsigned : Array UInt32 := #[if expected then 2 else 3]
    let floats : Array Float32 := #[if expected then 2 else 3]
    ck "signed array" (decide (int32_eq (signed, false))) expected
    ck "signed array reversed" (decide (int32_reverse_eq (signed, false))) expected
    ck "signed inequality" (decide (int32_ne (signed, false))) (!expected)
    ck "signed inequality reversed" (decide (int32_reverse_ne (signed, false))) (!expected)
    ck "unsigned array" (decide (uint32_eq (unsigned, false))) expected
    ck "unsigned array reversed" (decide (uint32_reverse_eq (unsigned, false))) expected
    ck "unsigned inequality" (decide (uint32_ne (unsigned, false))) (!expected)
    ck "unsigned inequality reversed" (decide (uint32_reverse_ne (unsigned, false))) (!expected)
    ck "float array" (decide (float_eq (floats, false))) expected
    ck "float array reversed" (decide (float_reverse_eq (floats, false))) expected
    ck "float inequality" (decide (float_ne (floats, false))) (!expected)
    ck "float inequality reversed" (decide (float_reverse_ne (floats, false))) (!expected)
    ck "nested equality" (decide (nested_eq (#[signed], false))) expected
    ck "nested inequality" (decide (nested_ne (#[signed], false))) (!expected)
    ck "nested floats" (decide (nested_single (#[floats], false))) expected
    ck "dyn hinted sequence" (decide (sparse_equal_dyn (signed, false))) expected
    ck "computed element" (decide (sparse_computed (signed, false))) expected
    ck "nested membership" (decide (sparse_nested_in (#[signed], false))) expected
    ck "binary32 membership" (decide (sparse_float_in (floats, false))) expected
    ck "binary32 order" (decide (sparse_float_order (floats, false))) expected
    ck "filtered signed" (decide (filter_signed (signed, false))) expected
    ck "filtered signed reversed" (decide (filter_signed_rev (signed, false))) expected
    ck "filtered signed inequality" (decide (filter_signed_ne (signed, false))) (!expected)
    ck "filtered signed reversed inequality" (decide (filter_signed_ne_rev (signed, false))) (!expected)
    ck "filtered unsigned" (decide (filter_unsigned (unsigned, false))) expected
    ck "filtered unsigned reversed" (decide (filter_unsigned_rev (unsigned, false))) (!expected)
    ck "filtered float" (decide (filter_float (floats, false))) expected
    ck "filtered float inequality" (decide (filter_float_ne (floats, false))) (!expected)
    ck "two filters" (decide (filter_twice (signed, false))) expected
    ck "filtered nested" (decide (filter_nested (#[signed], false))) expected
    let mixed : Std.HashMap UInt32 Int32 := .ofList [(unsigned[0]!, -1)]
    ck "unsigned key, signed value" (decide (sparse_mixed_keys (mixed, false))) expected
    ck "filtered unsigned key" (decide (keys_mixed_filter (mixed, false))) expected
    ck "mapped unsigned key" (decide (keys_mixed_copy (mixed, false))) expected
    let key := if expected then "k" else "other"
    let keyed := {cart with by_name := .ofList [(key, item)]}
    let counts : Std.HashMap String Int32 := .ofList [(key, item.qty)]
    ck "key presence and membership" (decide (sparse_member keyed)) expected
    ck "all keys" (decide (sparse_all keyed)) expected
    ck "key exists" (decide (sparse_exists keyed)) expected
    ck "one key" (decide (sparse_one keyed)) expected
    ck "filter keys" (decide (sparse_filter keyed)) expected
    ck "transform keys" (decide (sparse_transform keyed)) expected
    ck "load values by key" (decide (sparse_values keyed)) expected
    ck "filter and load" (decide (sparse_pick keyed)) expected
    ck "count selected values" (decide (sparse_one_lookup keyed)) expected
    ck "filter by value" (decide (sparse_filter_lookup keyed)) expected
    ck "presence before iterator" (decide (keys_present keyed)) expected
    ck "presence after iterator" (decide (keys_present_rev keyed)) expected
    ck "non-null key" (decide (keys_bare keyed)) true
    ck "key versus null" (decide (keys_null keyed)) false
    ck "null versus key" (decide (keys_null_rev keyed)) false
    ck "nonempty key" (decide (keys_size keyed)) true
    ck "lookup under key guard" (decide (keys_lookup keyed)) expected
    ck "key in list" (decide (keys_member keyed)) expected
    ck "key in map" (decide (keys_member_map keyed)) expected
    ck "key in literal" (decide (keys_wrapped keyed)) expected
    ck "filtered keys" (decide (keys_filter keyed)) expected
    ck "shadowed element and key" (decide (keys_shadow keyed)) expected
    ck "scalar values" (decide (keys_scalar (counts, false))) expected
    ck "string key method" (decide (keys_method (counts, false))) expected
    ck "filtered key index" (decide (keys_index (counts, false))) expected
    ck "map identity on keys" (decide (keys_identity (counts, false))) expected
    ck "value-only map hint" (decide (scalar_keys (counts, false))) expected
    ck "key and value hints" (decide (typed_keys (counts, false))) expected
    ck "definition shares binder name" (decide (CelCorpus.x n)) expected
    ck "contains Int64" (decide (contains_signed (#[if expected then 2 else 3], false))) expected
    ck "contains UInt64" (decide (contains_unsigned (#[if expected then 2 else 3], false))) expected
    ck "contains Float" (decide (contains_single (#[if expected then 2 else 3], false))) expected
    ck "indexed item hint" (decide (hint_qty cart)) expected
    ck "iterator item hint" (decide (hint_enabled cart)) expected
    ck "map value hint" (decide (hint_map cart)) expected
    ck "array of maps hint" (decide (hint_pages cart)) expected
    ck "nested item hints" (decide (hint_nested #[.ofList [("k", cart)]])) expected
    ck "parenthesized Array" (decide (paren_array #[n])) expected
    ck "parenthesized HashMap" (decide (paren_map (.ofList [("k", n)]))) expected
    ck "product notation" (decide (prod_pair (n, 0, 1))) expected
    ck "escaped type" (decide (prod_escaped (n, false))) expected
    ck "arrow type" (decide (prod_arrow (n, id))) expected
    ck "escaped array" (decide (prod_escaped_all #[(1, true), (n, false)])) expected
    ck "product map" (decide (prod_pair_map (.ofList [("k", (n, 0, 1))]))) expected
    ck "escaped nested" (decide (prod_escaped_map #[.ofList [("k", (n, true))]])) expected
    let fields : CelTest.Helpers := ⟨2, n, n⟩
    let msg : CelTest.Envelope := ⟨some fields, some fields, if expected then some fields else none⟩
    ck "reserved fields" (decide (proto_reserved fields)) expected
    ck "reserved presence" (decide (proto_presence fields)) expected
    ck "reserved getter" (decide (proto_nested msg)) expected
    ck "hinted getter" (decide (proto_hinted msg)) expected
    ck "nested presence" (decide (proto_nested_presence msg)) expected

  ck "empty product transform" (decide (empty_prod (1, false))) true
  ck "empty map product" (decide (empty_prod_map (1, false))) true
  ck "empty nested product" (decide (empty_prod_nested (1, false))) true
  ck "empty structure transform" (decide (empty_struct ⟨#[], {}, #[]⟩)) true
  ck "empty nested structure" (decide (empty_struct_nested ⟨#[], {}, #[]⟩)) true
  ck "empty entry transform" (decide (empty_entry (1, false))) true
  ck "empty escaped product" (decide (empty_escaped (1, false))) true
  ck "empty sequence comparison" (decide (sparse_empty_eq (#[], false))) true
  ck "unsigned equality at CEL width" (decide (sparse_uwide (#[0], false))) false
  ck "signed equality at CEL width" (decide (sparse_swide (#[Int32.maxValue], false))) false
  ck "double comparison at CEL width" (decide (sparse_round (#[Float32.ofBits 0x3dcccccd], false))) false
  ck "different present value" (decide (same_map_ne (.ofList [("k", "other")], false))) true
  -- Narrowing the needle would wrap either integer or round the double to 0.1f.
  ck "contains signed overflow" (decide (contains_signed_wide (#[Int32.minValue], false))) false
  ck "contains unsigned overflow" (decide (contains_unsigned_wide (#[0], false))) false
  ck "contains double precision" (decide (contains_single_wide (#[Float32.ofBits 0x3dcccccd], false))) false

  let unknown := Std.HashMap.ofList [(9, #[Protobuf.Encoding.ProtoVal.VARINT 42])]
  let d : Cel.Duration := { seconds := 1, «Unknown.Fields» := unknown }
  let t : Cel.Timestamp := { seconds := 1, «Unknown.Fields» := unknown }
  ck "duration with unknown fields" (decide (boundary_a_unique #[d])) true
  ck "duration wire-only difference" (decide (boundary_a_unique #[d, Cel.Duration.mk 1 0])) false
  ck "timestamp with unknown fields" (decide (wire_timestamp #[t])) true
  ck "timestamp wire-only difference" (decide (wire_timestamp #[t, Cel.Timestamp.mk 1 0])) false
  for k in [LiteralKey.signed 1, .signed (2^63), .unsigned (2^64)] do
    let m := Std.HashMap.ofList [(k, true)]
    let valid := k == .signed 1
    ck "wire field beside nested map" (decide (wire_nested ⟨unknown, ⟨m⟩⟩)) valid
    ck "ordinary map with reserved name" (decide (wire_named ⟨m, false⟩)) valid
  ck "duration equality ignores unknown fields" (d == Cel.Duration.mk 1 0) true
  ck "duration inequality observes nanos" (d != Cel.Duration.mk 1 1) true
  ck "timestamp equality ignores unknown fields" (t == Cel.Timestamp.mk 1 0) true
  ck "timestamp inequality observes nanos" (t != Cel.Timestamp.mk 1 1) true

  -- These closed reads must stay behind their bounds checks even in a
  -- native executable, where constant values can be initialized eagerly.
  ck "empty constant" (((#[] : Array Int64)[(0 : Int64)]?).isNone) true
  ck "negative constant" ((#[7, 8][(-1 : Int64)]?).isNone) true
  ck "past last constant" ((#[7, 8][(2 : Int64)]?).isNone) true
  ck "last constant" (#[7, 8][(1 : Int64)]? == some 8) true

  let xs := #["a", "b"]
  ck "dynamic double position" (Cel.Numeric.lookup? xs (Cel.Numeric.ofFloat 0.0) == some "a") true
  ck "dynamic unsigned position" (Cel.Numeric.lookup? xs (.unsigned 1) == some "b") true
  for idx in [0.5, -1.0, Float.ofBits 0x7ff0000000000000, Float.ofBits 0x7ff8000000000001] do
    ck "invalid dynamic double position" (Cel.Numeric.lookup? xs (Cel.Numeric.ofFloat idx)).isNone true
  ck "unsigned position overflows int64" (Cel.Numeric.listIndex? (.unsigned (2^63))).isNone true
  ck "double position overflows int64" (Cel.Numeric.listIndex? (.double 0x43e0000000000000)).isNone true

  -- regex (Cel.regexMatch = RE2 PartialMatch semantics)
  ck "re: search" (regexMatch "hello world" "world") true
  ck "re: anchored" (regexMatch "say hello" "^hello") false
  ck "re: class" (regexMatch "user_42" "^[a-z0-9_]+$") true
  ck "re: class neg" (regexMatch "User_42" "^[a-z0-9_]+$") false
  ck "re: perl" (regexMatch "a1 b2" "\\w\\d\\s\\w\\d") true
  ck "re: alt" (regexMatch "dog" "^(cat|dog)$") true
  ck "re: leading zero literal" (regexMatch "x{02}" "^(cat|x{02}|dog)$") true
  ck "re: leading zero no repeat" (regexMatch "xx" "^(cat|x{02}|dog)$") false
  ck "re: leading zero open" (regexMatch "a{02,}" "^a{02,}$") true
  ck "re: leading zero high" (regexMatch "a{1,02}" "^a{1,02}$") true
  ck "re: malformed counts" (regexMatch "a{2b{,3}c{1,x}" "^a{2b{,3}c{1,x}$") true
  ck "re: single zero" (regexMatch "cc" "^a{0}b{0,1}c{0,}$") true
  ck "re: non-greedy" (regexMatch "abbbb" "^a{1,2}?b{3,}?$") true
  ck "re: bound" (regexMatch "aaa" "^a{2,3}$") true
  ck "re: bound over" (regexMatch "aaaa" "^a{2,3}$") false
  ck "re: dot no nl" (regexMatch "a\n" "^a.$") false
  ck "re: uuid" (regexMatch "550e8400-e29b-41d4-a716-446655440000"
    "^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$") true
  ck "re: pathological terminates" (regexMatch "aaaaaaaaaaaaaaaaaaaac" "(a*)*b$") false
  ck "re: folded literal brace" (regexMatch "a{2" "[Aa]{2") true
  ck "re: unrelated alternative" (regexMatch "a{2" "B.|[Aa]{2") true
  ck "re: mixed folding" (regexMatch "a{2" "A.|[Aa]{2") false
  for pattern in ["A.|[Aa]{2", "[Aa]x|A.", "A.|[aA]x", "A.|(?:A|a)x",
      "A{2}.|[Aa]{2,2}x", "pA.|p[Aa]x", "Δ.|[δΔ]x", "[A].|[\\x41-\\x41a]x",
      "A.|[^\\x00-@B-\\x60b-\\x{10ffff}]x"] do
    ck s!"re acc: mixed folding {pattern}" (Cel.Regex.accepts pattern) false
  ck "re: invalid pattern" (regexMatch "x" "(?i)x") false

  -- Representative cases from the admission corpus in Test/Parity.
  ck "re acc: literal" (Cel.Regex.accepts "abc") true
  ck "re acc: class range esc" (Cel.Regex.accepts "^[a-z0-9_.\\-]+$") true
  ck "re acc: perl classes" (Cel.Regex.accepts "\\d\\D\\w\\W\\s\\S") true
  ck "re acc: hex escapes" (Cel.Regex.accepts "\\x41\\x{1F600}") true
  ck "re acc: bounds" (Cel.Regex.accepts "a{2}b{3,}c{4,5}") true
  ck "re acc: groups alt" (Cel.Regex.accepts "(?:ab|cd)+(e|f)?") true
  ck "re acc: literal brace" (Cel.Regex.accepts "a{b") true
  ck "re acc: class lead bracket" (Cel.Regex.accepts "[]a]") true
  ck "re acc: trailing dash" (Cel.Regex.accepts "[a-]") true
  ck "re acc: flags" (Cel.Regex.accepts "(?i)x") false
  ck "re acc: word boundary" (Cel.Regex.accepts "\\bx") false
  ck "re acc: named group" (Cel.Regex.accepts "(?P<n>x)") false
  ck "re acc: posix class" (Cel.Regex.accepts "[[:alpha:]]") false
  ck "re acc: mixed posix class" (Cel.Regex.accepts "[^a[:digit:]]") false
  ck "re acc: octal escape" (Cel.Regex.accepts "\\012") false
  ck "re acc: empty hex escape" (Cel.Regex.accepts "\\x{}z") false
  ck "re acc: reversed range" (Cel.Regex.accepts "[z-a]") false
  ck "re acc: bracket range" (Cel.Regex.accepts "[]-a]") false
  ck "re acc: missing operand" (Cel.Regex.accepts "{2}") false
  ck "re acc: stacked" (Cel.Regex.accepts "a{2}{3}") false
  ck "re acc: nested at limit" (Cel.Regex.accepts "(a{50}){20}") true
  ck "re acc: nested over limit" (Cel.Regex.accepts "(a{50}){21}") false
  -- Lean retains branches that Go can merge into a single character.
  let unmerged := "(?:(?:" ++ String.join (List.replicate 1678 "a|") ++ "a){500}){2}"
  ck "re acc: unmerged program too large" (Cel.Regex.accepts unmerged) false
  let nested := fun (n : Nat) (body : String) =>
    String.ofList (List.replicate n '(') ++ body ++ String.ofList (List.replicate n ')')
  for body in ["a|b|(?:a|b|zz)", "(?:zz|a|b)|a|b", "[ab]|(?:(?:a|b)|zz)",
      "a|b|(?:a|b|(?:a|b|zz))"] do
    ck s!"re acc: merged alternatives {body}" (Cel.Regex.accepts (nested 998 body)) false
  ck "re acc: merged within limit" (Cel.Regex.accepts (nested 994 "a|b|(?:a|b|zz)")) true
  ck "re acc: factored within limit" (Cel.Regex.accepts (nested 985 ".....x|.....y")) true
  ck "re acc: factored dots" (Cel.Regex.accepts (nested 995 ".....x|.....y")) false
  ck "re acc: longer factored run" (Cel.Regex.accepts (nested 990 "..........x|..........y")) false
  ck "re acc: nested factored alternatives"
    (Cel.Regex.accepts (nested 987 "..........x|..........y|.....z|.z|z")) false
  let fixed := String.join (List.replicate 8 ".{2}")
  ck "re acc: factored fixed repeats" (Cel.Regex.accepts (nested 991 (fixed ++ "x|" ++ fixed ++ "y"))) false
  ck "re acc: zero nested inside" (Cel.Regex.accepts "((a{0}){500}){3}") false
  ck "re acc: zero nested outside" (Cel.Regex.accepts "((a{500}){0}){3}") true
  ck "re acc: big bound" (Cel.Regex.accepts "a{513}") false
  ck "re acc: bad bounds" (Cel.Regex.accepts "a{3,2}") false
  ck "re acc: unterminated class" (Cel.Regex.accepts "[abc") false
  ck "re acc: unterminated group" (Cel.Regex.accepts "(ab") false
  ck "re acc: stray paren" (Cel.Regex.accepts "ab)") false
  ck "re acc: trailing backslash" (Cel.Regex.accepts "ab\\") false
  ck "re acc: bad escape" (Cel.Regex.accepts "\\q") false
  ck "re acc: lone quantifier" (Cel.Regex.accepts "*a") false

  -- CEL arithmetic error side-conditions (overflow ⇒ rule fails)
  ck "arith: i64 add max" (Cel.addOk (9223372036854775807 : Int64) 1) false
  ck "arith: i64 add ok" (Cel.addOk (9223372036854775806 : Int64) 1) true
  ck "arith: i64 sub min" (Cel.subOk (-9223372036854775808 : Int64) 1) false
  ck "arith: i64 mul over" (Cel.mulOk (4611686018427387904 : Int64) 2) false
  ck "arith: i64 neg min" (Cel.negOk (-9223372036854775808 : Int64)) false
  ck "arith: i64 neg ok" (Cel.negOk (-9223372036854775807 : Int64)) true
  ck "arith: duration neg min" (Cel.negOk (Cel.Duration.mk (-9223372036) (-854775808))) false
  ck "arith: u64 sub under" (Cel.subOk (0 : UInt64) 1) false
  ck "arith: u64 add max" (Cel.addOk (18446744073709551615 : UInt64) 1) false
  ck "arith: u64 mul ok" (Cel.mulOk (3 : UInt64) 5) true
  ck "arith: u64 add boundary" (Cel.addOk (0 : UInt64) 18446744073709551615) true
  ck "arith: u64 mul zero" (Cel.mulOk (0 : UInt64) 18446744073709551615) true
  ck "arith: u64 mul boundary" (Cel.mulOk (3 : UInt64) 6148914691236517205) true
  ck "arith: u64 mul over" (Cel.mulOk (3 : UInt64) 6148914691236517206) false
  ck "arith: u32 mul zero" (Cel.mulOk (0 : UInt32) 4294967295) true
  ck "arith: u32 mul boundary" (Cel.mulOk (3 : UInt32) 1431655765) true
  ck "arith: u32 mul over" (Cel.mulOk (3 : UInt32) 1431655766) false
  ck "arith: i32 mul over" (Cel.mulOk (2000000000 : Int32) 2) false
  ck "arith: i32 add ok" (Cel.addOk (2147483646 : Int32) 1) true
  ck "arith: u32 add over" (Cel.addOk (4294967295 : UInt32) 1) false
  ck "arith: nat sub under" (Cel.subOk (0 : Nat) 1) false
  ck "arith: nat sub ok" (Cel.subOk (1 : Nat) 1) true
  ck "arith: string concat total" (Cel.addOk "a" "b") true

  -- guarded translations decide with CEL error semantics: an out-of-range
  -- index or overflowing arithmetic falsifies the guarded proposition
  ck "guard: index in range" (guardIdx #[7, 8]) true
  ck "guard: index oob fails" (guardIdx #[]) false
  ck "guard: index oob fails under negation" (guardIdxNeg #[]) false
  ck "guard: index negation in range" (guardIdxNeg #[3]) true
  ck "guard: map key present" (guardKey (Std.HashMap.ofList [("env", "prod")])) true
  ck "guard: map key missing fails" (guardKey (Std.HashMap.ofList [])) false
  ck "guard: map key missing fails under ne" (guardKeyNe (Std.HashMap.ofList [])) false
  ck "guard: overflow falsifies" (guardAdd 9223372036854775807) false
  ck "guard: in-range arithmetic exact" (guardMul 21) true

  -- Shortest decimal strings around a power of two with asymmetric spacing.
  ck "decimal: predecessor of 2^89" (Decimal.formatBits 0x457fffffffffffff == "6.189700196426901e+26") true
  ck "decimal: 2^89" (Decimal.formatBits 0x4580000000000000 == "6.189700196426902e+26") true
  ck "decimal: successor of 2^89" (Decimal.formatBits 0x4580000000000001 == "6.189700196426903e+26") true
  ck "decimal: 2^-1074" (Decimal.formatBits 1 == "5e-324") true
  ck "decimal: 2^-1022" (Decimal.formatBits 0x0010000000000000 == "2.2250738585072014e-308") true

  ck "double: exact midpoint rounds down to even"
    (Decimal.parseBits? "0x1.00000000000008p0" == some 0x3ff0000000000000) true
  ck "double: exact midpoint rounds up to even"
    (Decimal.parseBits? "0x1.00000000000018p0" == some 0x3ff0000000000002) true
  ck "double: negative underflow" (Decimal.parseBits? "-0x1p-1075" == some 0x8000000000000000) true
  ck "double: rounded overflow" (Cel.toDoubleOk "0x1.fffffffffffff8p1023") false
  ck "double: invalid separator" (Cel.toDoubleOk "1._5") false

  -- hostnames / emails
  ck "hostname" "example.com".isHostname true
  -- One trailing dot is the DNS root and is accepted; two are not.
  ck "hostname trailing dot" "example.com.".isHostname true
  let label := String.ofList (List.replicate 63 'a')
  let fullName := ".".intercalate [label, label, label, (label.drop 2).toString]
  ck "hostname at 253 characters" fullName.isHostname true
  ck "hostname root dot counts toward limit" (fullName ++ ".").isHostname false
  ck "hostname double trailing dot" "example.com..".isHostname false
  ck "hostname hyphens" "-bad.com".isHostname false
  ck "hostname numeric tld" "abc.123".isHostname false
  ck "email" "simple@example.com".isEmail true
  ck "email plus" "x+y_z@sub.example.com".isEmail true
  ck "email no at" "no-at-sign".isEmail false
  -- protovalidate's email grammar is the HTML standard's, not RFC 5322's:
  -- dots are ordinary local-part characters and a numeric TLD is fine.
  ck "email dot lead" ".lead@example.com".isEmail true
  ck "email numeric tld" "a@0.1.2.3".isEmail true
  ck "email bad domain" "a@-bad.com".isEmail false
  ck "email two ats" "a@b@example.com".isEmail false

  -- ips / prefixes / host-and-port
  ck "ipv4" ("192.168.0.1".isIp 4) true
  ck "ipv4 leading zero" ("01.2.3.4".isIp 4) false
  ck "ipv6 compressed" ("2001:db8::8a2e:370:7334".isIp 6) true
  ck "ipv6 v4 tail" ("::ffff:192.168.0.1".isIp 6) true
  ck "ipv6 uncompressed v4 tail" ("1:2:3:4:5:6:192.0.2.1".isIp 6) true
  ck "ipv6 v4 before compression" ("192.0.2.1::1".isIp 6) false
  ck "ipv6 v4 before trailing compression" ("2001:db8:192.0.2.1::".isIp 6) false
  ck "ipv6 v4 before final group" ("::192.0.2.1:1".isIp 6) false
  ck "ipv6 double comp" ("1::2::3".isIp 6) false
  ck "ip any" ("::1".isIp) true
  -- RFC 4007 zone identifiers: any non-empty suffix after '%'.
  ck "ipv6 zone id" ("fe80::1%en0".isIp 6) true
  ck "ipv6 zone with another percent" ("::%a%b".isIp 6) true
  ck "ipv6 empty zone id" ("fe80::1%".isIp 6) false
  ck "prefix strict ok" ("192.168.0.0/24".isIpPrefix 4 true) true
  ck "prefix strict host bits" ("192.168.0.1/24".isIpPrefix 4 true) false
  ck "prefix loose" ("192.168.0.1/24".isIpPrefix 4 false) true
  ck "prefix mapped IPv4 host bits" ("::ffff:192.0.2.1/120".isIpPrefix 6 true) false
  ck "prefix mapped IPv4 network" ("::ffff:192.0.2.0/120".isIpPrefix 6 true) true
  ck "prefix leading zero" ("192.168.0.0/024".isIpPrefix 4 false) false
  ck "prefix len over" ("10.0.0.0/33".isIpPrefix 4 false) false
  -- A prefix admits no zone identifier.
  ck "prefix zone id" ("fe80::1%en0/64".isIpPrefix 6 false) false
  ck "hostport" ("example.com:8080".isHostAndPort true) true
  ck "hostport required" ("example.com".isHostAndPort true) false
  ck "hostport v6" ("[::1]:80".isHostAndPort true) true
  ck "hostport v6 zone" ("[::1%en0]:80".isHostAndPort true) true
  ck "hostport big port" ("example.com:99999".isHostAndPort true) false
  ck "hostport zero" ("example.com:0".isHostAndPort true) true
  ck "hostport leading zero" ("example.com:080".isHostAndPort true) false
  -- Separators are found from the right: the zone eats the inner ']'.
  ck "hostport v6 zone bracket" ("[::0%00]]".isHostAndPort false) true

  -- uris
  ck "uri" "https://example.com/path?q=1#frag".isUri true
  ck "uri urn" "urn:isbn:0451450523".isUri true
  ck "uri relative not abs" "//host/path".isUri false
  ck "uri bad pct" "https://example.com/%zz".isUri false
  -- IP-literal alternatives: IPvFuture and RFC 6874 zone identifiers.
  ck "uri ipvfuture" "https://[v7.host:x]".isUri true
  ck "uri ipv6 zone" "https://[::1%25eth0]".isUri true
  ck "uri ipv6 bare zone" "https://[::1%eth0]".isUri false
  -- Percent-encoding in a host must spell a UTF-8 sequence.
  ck "uri host pct utf8" "https://foo%c3%96".isUri true
  ck "uri host pct bad utf8" "https://foo%c3x%96".isUri false
  ck "uri host surrogate" "https://foo%ED%A0%80".isUri false
  ck "uri host overlong" "https://foo%C0%AF".isUri false
  ck "uri host last scalar" "https://foo%F4%8F%BF%BF".isUri true
  ck "uriref relative" "./relative/path".isUriRef true
  ck "uriref frag" "#frag".isUriRef true
  ck "uriref space" "a b".isUriRef false

  -- time
  ck "ts parse" ((Timestamp.parse? "2030-01-01T00:00:00Z").map (·.seconds) == some 1893456000) true
  ck "ts offset" ((Timestamp.parse? "2024-02-29T12:30:45.123456789+05:30").map (·.seconds) == some 1709190045) true
  ck "ts not leap" (Timestamp.parse? "2023-02-29T00:00:00Z").isSome false
  ck "ts single-digit hour, decimal comma and offset limit"
    ((Timestamp.parse? "1970-01-02T1:00:00,1234567899+24:60").map Timestamp.format ==
      some "1970-01-01T00:00:00.123456789Z") true
  ck "ts offset beyond limit" (Timestamp.parse? "1970-01-02T01:00:00+24:61").isSome false
  ck "ts lowercase separator" (Timestamp.parse? "1970-01-01t00:00:00Z").isSome false
  ck "ts lowercase zone" (Timestamp.parse? "1970-01-01T00:00:00z").isSome false
  ck "dur parse" ((Duration.parse? "1h2m3.5s").map (fun d => (d.seconds, d.nanos)) == some (3723, 500000000)) true
  ck "dur negative" ((Duration.parse? "-300ms").map (·.nanos) == some (-300000000)) true
  let nanos := fun s => (Duration.parse? s).map (·.toTotalNanos)
  ck "dur max" (nanos "9223372036854775807ns" == some 9223372036854775807) true
  ck "dur max truncated" (nanos "9223372036854775807.4ns" == some 9223372036854775807) true
  ck "dur max rounded overflow" (nanos "9223372036854775807.99999999999999999ns").isSome false
  ck "dur min" (nanos "-9223372036854775808ns" == some (-9223372036854775808)) true
  ck "dur min rounded overflow" (nanos "-9223372036854775808.99999999999999999ns").isSome false
  ck "dur unit divided before multiplication" (nanos "0.00000000005000m" == some 2) true
  ck "dur fractional precision cutoff" (nanos "0.016000000000000000000024s" == some 15999999) true
  ck "dur uint64 sum" (nanos "9223372036854775808ns9223372036854775808ns" == some 0) true
  -- dyn(duration(dyn('9223372036854775807.99999999999999999ns'))) != null
  ck "dur dynamic overflow vs null"
    (decide (if Cel.durationOk "9223372036854775807.99999999999999999ns" then True else False)) false
  ck "ts sub" ((timestamp "2030-01-02T00:00:00Z" - timestamp "2030-01-01T00:00:00Z") == duration "24h") true
  let epoch := Timestamp.mk 0 0
  ck "ts sub duration negation overflow" (Cel.subOk epoch (duration "-9223372036854775808ns")) false
  ck "ts diff whole seconds overflow" (Cel.subOk (Timestamp.mk 9223372037 0) (Timestamp.mk 0 145224193)) false
  ck "ts diff max" (Cel.subOk (Timestamp.mk 9223372036 854775807) epoch) true
  ck "ts diff min" (Cel.subOk (Timestamp.mk (-9223372036) 0) (Timestamp.mk 0 854775808)) true
  ck "ts add" ((timestamp "2030-01-01T00:00:00Z" + duration "48h") == timestamp "2030-01-03T00:00:00Z") true
  ck "dur total hours" ((duration "26h30m").getHours == 26) true

  -- refinement-style props decide at runtime
  ck "decide prop" (decide (Cel.contains "hello world" "lo w" ∧ "a@b.co".isEmail)) true

  let failed ← bad.get
  if failed.isEmpty then
    IO.println "all runtime assertions passed"
  else do
    for f in failed do IO.eprintln s!"FAIL {f}"
    throw (IO.userError s!"{failed.length} runtime assertions failed")
