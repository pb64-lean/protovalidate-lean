# protovalidate-lean

[![CI](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/ci.yml) [![Assurance](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/assurance.yml/badge.svg?branch=main)](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/assurance.yml)

Generate Lean 4 refinement types, validators, and kernel-checked proofs from
[Protovalidate](https://github.com/bufbuild/protovalidate) annotations.
The protoc plugin, CEL frontend, elaborators, and runtime are written in Lean.
Production Bazel and Lake builds do not require Go. The supported rule set
and [conformance scope](#official-conformance-the-supported-slice) are below.

```sh
lake build
.lake/build/bin/cel2lean 'this > 0'
```

Bazel fetches public GitHub archives for `rules_lean`, `lean-common-utils`,
`grpc-lean` (including its protobuf runtime and binary codec modules),
`http2-lean`, and `tls13-lean`.
`MODULE.bazel` pins each archive to a commit and verifies it with SHA-256
integrity. Lake pins its dependencies by commit using public GitHub URLs.

| Repository | Pinned commit | GitHub archive integrity |
| --- | --- | --- |
| `rules_lean` | `adb58bc254ef17660fe151877ec87247eda17756` | `sha256-gqaNykmztEYMDSP01ykwB0FV3GUVpvuHs/xKlj4QsfY=` |
| `lean-common-utils` | `1127e3438dcabe2920224714008a75466d5ea123` | `sha256-Nh+ief3YtcykINvzv3fBifQQxXNXCIyzR+IXv6gaxvM=` |
| `grpc-lean` | `4f64dbc49dcd8567b8591c0feebc077744d7c69b` | `sha256-GzcqtNaJVYCbopxPzAKkAFMiq8yfgYjO3JLjGqEWLrg=` |
| `http2-lean` | `5350b5c1be849925dad797f0bd4966588a3839ed` | `sha256-aOCe+qQSimDjTY/bReA9TdDH/JvKtYjIozCXgkEqUsA=` |
| `tls13-lean` | `025ec49c68e3a6ef5f1745d3e3e52258b44a54c7` | `sha256-jWFaMc2SIsA/He6vezl9RIdiDr+XqG9FcnDx/SDYYI0=` |

Bazel uses the Lean 4.35.0 toolchain from `@rules_lean//nix:toolchain.nix`.
The checked-in `lean-toolchain` names the same release for Lake and editors.

Each CEL-annotated field gets a **Lean subtype** refining its plain field
type by the proposition the expression denotes. For example, this rule

```proto
string name = 1 [(buf.validate.field).cel = {
  id: "name.len", expression: "this.size() <= 100 && this.startsWith('foo')"
}];
```

corresponds to the field type

```lean
{ x : String //
    (if h : x.size < 9223372036854775808 then x.size ≤ 100 else False) ∧
    x.startsWith "foo" }
```

The guard checks that the size fits in a signed 64-bit CEL integer.

The base types are exactly the types grpc-lean's protobuf codegen produces
(`Int32`/`Int64`/`UInt32`/`UInt64`, `Float`/`Float32`, `Bool`, `String`,
`ByteArray`, `Array α` for repeated, `Std.HashMap κ ν` for maps, `Option α`
for explicit presence, verbatim snake_case field names), and the proposition
is compositional at CEL granularity — the constraint a Lean author would have
written by hand, never an opaque "satisfies this CEL string" predicate.

## Full pipeline

Add `protovalidate_lean` to your Bazel root. Copy the archive overrides
and Lean toolchain setup from [MODULE.bazel](MODULE.bazel) into the root,
where Bazel applies them. Use the upstream `protovalidate` module at 1.2.2.
[The downstream fixture](integration/downstream/test.sh) builds a separate
consumer with those exact pins and the unpatched upstream `validate_proto`.

```starlark
load("@protobuf//bazel:proto_library.bzl", "proto_library")
load("@rules_lean_grpc//:defs.bzl", "lean_proto_library")
load("@protovalidate_lean//protovalidate:defs.bzl", "lean_protovalidate_library")

proto_library(
    name = "shipping_proto",
    srcs = ["shipping.proto"],
    deps = ["@protovalidate//proto/protovalidate/buf/validate:validate_proto"],
)

lean_proto_library(name = "shipping_lean", proto = ":shipping_proto")

lean_protovalidate_library(
    name = "shipping_valid",
    proto = ":shipping_proto",
    lean_proto = ":shipping_lean",   # base types the refinements wrap
)
```

The rule runs the Lean executable `protoc-gen-lean-protovalidate` and
compiles the resulting modules against the base types. The plugin decodes
`CodeGeneratorRequest` with grpc-lean and builds a descriptor and option
index, including validation and authorization extensions. For each message
with rules the `<package>.Valid` namespace provides

- a **structure** whose annotated fields are subtypes of the base field types
  and whose message-level rules are dependent Prop fields over the value
  fields;
- **`ValidPred : Base → Prop`**, the declarative validity predicate: a Prop
  structure with one field per rule conjunct, phrased over the *base* value;
- **`validate : Base → Except Protovalidate.Violation Valid`**, deciding each
  rule (an evidence-carrying `Decision (ValidPred b)` under the hood, so the
  proofs flow into the structure) or reporting the first violation with its
  rule id, plus a `Decidable (ValidPred b)` instance;
- kernel-checked **soundness/completeness theorems** tying the two together
  (see below);
- **`toBase : Valid → Base`**, forgetting refinements;
- **`decodeValid : ByteArray → Except String Valid`**, composing the base
  wire decoder with validation.

## Authenticated gRPC method policies

Authorization belongs on the RPC method, not in a client-controlled request
envelope. This repository publishes `pb64.authz.v1.Principal` (`uint64 id`,
flat and unique `repeated string roles`) and the
`(pb64.authz.v1.method)` MethodOptions extension. A protected method keeps its
ordinary protobuf request type:

```proto
import "pb64/authz/v1/annotations.proto";

rpc Create(CreateRequest) returns (Reply) {
  option (pb64.authz.v1.method) = {
    require_authenticated: true
    cel: {
      id: "authz.create.self"
      expression: "this.principal.id == this.request.user_id"
    }
    cel: {
      id: "authz.create.editor"
      expression:
        "'editor' in this.principal.roles || 'admin' in this.principal.roles"
    }
  };
}
```

Use the companion macro instead of the message-only macro:

```starlark
load(
    "@protovalidate_lean//protovalidate:defs.bzl",
    "lean_protovalidate_grpc_library",
)

proto_library(
    name = "api_proto",
    srcs = ["api.proto"],
    deps = [
        "@protovalidate_lean//proto/pb64/authz/v1:annotations_proto",
        "@protovalidate//proto/protovalidate/buf/validate:validate_proto",
    ],
)

lean_protovalidate_grpc_library(
    name = "api_valid",
    proto = ":api_proto",
    lean_proto = ":api_lean",
)
```

For `service WidgetService { rpc Create(...) ... }`, generation adds a
parallel `Valid.WidgetService` whose handler consumes
`WidgetService.CreateCall`. That private-constructor call exposes a validated
shared Principal, the validated request, and
`CreatePolicy principal request`, with one named proof per CEL constraint.
`WidgetService.register registry authenticator service` first preflights the
complete method-name batch and returns `Except Grpc.DuplicateMethod
Grpc.Registry`; on success it authenticates at
`END_HEADERS`, before request DATA; then request-rule failures map to
`INVALID_ARGUMENT` and method-policy failures to `PERMISSION_DENIED`.
Authentication failures preserve the authenticator's status, normally
`UNAUTHENTICATED`. Methods without the option remain public, while an option
with no CEL entries is authentication-only.

Every generated RPC checks that `valid_deps` covers constrained imported
requests and their validated children. This includes public methods and
inbound streams. The generated stream handler validates each message as it
is consumed. Comprehension variables are renamed when they would capture
a reference to the outer request, principal, or another enclosing value.

V1 method policies support unary and server-streaming methods, which have one
inbound request to authorize. An annotation on a client-streaming or
bidirectional method is a code-generation error rather than an implicit
per-message or whole-stream policy. Role implication is never hidden in the
common Principal: policies must explicitly say, for example, editor or admin.
See `examples/authz/` for a compiling service and proof-consuming handlers.

Lake builds `Pb64AuthzGenerated` and `Pb64AuthzValidGenerated` from the
three canonical modules in [generated/](generated/). It needs only the
pinned Lean packages. Native applications importing generated validators
also use the POSIX adapter from the pinned HTTP/2 package. Lake links
it automatically. Both codegen executables build independently of the
transport. Bazel generates these modules directly from the protos.
`//Test:authz_freshness_test` checks byte equality for each file.
`Test/lake_smoke.sh` builds and runs a native application that decodes
a principal, checks the refined value and rejects duplicate roles.
After changing the schemas or generators, refresh the snapshots with

```sh
bazel build //proto/pb64/authz/v1:{annotations_lean_gen,principal_lean_gen,principal_valid_gen}
for path in Pb64Authz/{annotations,principal}.lean Pb64AuthzValid/principal.lean; do
  install -m644 "$(bazel info bazel-bin)/proto/pb64/authz/v1/$path" "generated/$path"
done
bazel test //Test:authz_freshness_test
```

### Soundness and completeness theorems

Every generated message additionally carries `M.ValidPred : Base → Prop` — a
declarative Prop structure with one named field per rule conjunct (presence
conjuncts for `required` Option shapes, `∀ x, b.f = some x → …` for optional
rules, `∀ x ∈ b.f, Elem.ValidPred x` for repeated-message elements, nested
`ValidPred`s for embedded messages, and the message-level CEL Props) — and
kernel-checked theorems relating it to the procedural validator:

```lean
theorem M.validate_sound    : M.validate b = .ok v → M.ValidPred b
theorem M.validate_complete : M.ValidPred b → (M.validate b).isOk
theorem M.decodeValid_sound : M.decodeValid bytes = .ok v →
    ∃ b, Base.decode bytes = .ok b ∧ M.validate b = .ok v
```

The decision `M.checkPred b : Protovalidate.Decision (M.ValidPred b)` returns
a proof or the first violation in rule order together with a refutation.
`derive_validator` constructs the common API using the generic `Decision`
lemmas. Clients can project `(M.validate_sound h).items_elems` directly on
the input, or use a refined field's `.property`. The
[consumer test](integration/downstream/Check.lean) demonstrates both forms.

Exact-policy `lean_assurance_test` targets audit axiom closures at
compile time (no `sorryAx`, standard axioms only), covering both the instances
and the scheme they instantiate.  Each target also pins the definitional type
of every principal theorem and the complete in-scope inventory of unsafe,
partial, opaque, `@[implemented_by]`, `@[extern]`, and native dependencies.
The 23 exact policies check 423 principal statement entries, including all
238 original pins. [The parity gate](Test/Parity/README.md) checks the
original statements, trust limits and audit scopes independently.
`CommonUtils` modules are audited in `lean-common-utils`. Selected targets include

| target | principal theorems |
|---|---|
| `//Test:generated_witness_assurance` | All 75 `schema_verified` theorems with concrete backends and discharged default lookups |
| `//lean:compiler_certificate_assurance` | CEL compiler contracts, projection laws and compositional validator certificates |
| `//lean:regex_assurance` | Grammar, admission, compilation and search |
| `//lean:runtime_assurance` | the generic `Decision` lemmas (`pred_of_toExcept_ok`, `toExcept_isOk`, `decodeThenValidate_sound`), the presence plumbing, `size_mapArray` — plus a scan of the whole `Protovalidate.Cel`/`Runtime` surface the generated propositions are stated over |
| `//lean:format_laws_assurance` | the `Cel.Format` recognizer laws (see [format assurance](#format-assurance)), headed by `ipv4Value?_lt` |
| `//examples/authz:authorized_service_assurance` | soundness and completeness of the generated policies for `ExampleService` and `SelectionService` |
| `//examples/shipping:shipping_valid_assurance` | `shipping.v1.Valid.{Order,Item}` source preservation, validator soundness/completeness, decode, and the validated `Order.payer_Type` sum |
| `//examples/shipping:inventory_valid_assurance` | source preservation across scalar, optional, oneof, nested, repeated, and map examples; `Product`/`Payment` validator and decode laws |
| `//examples/common:money_valid_assurance` | `common.v1.Valid.Money` — the cross-target embed, audited at its source |

A repeated-message refinement carries validated elements. A CEL rule on the
array observes their base projections. `M.toBase` can drop unknown wire
fields, so equality of whole wire messages would be too strong. The
reconstruction laws prove preservation of the fields observed by validation,
including explicit presence and nested repeated fields.

### Standard rules

The generator constructs Lean predicates directly from standard rule
descriptors. Standard rules and custom CEL expressions share refinement
types and validation decisions. Schema certificates check the generated
predicates against the rule semantics.

- **numerics** (all 12 int/uint/float kinds): `const`, `lt/lte/gt/gte`
  (including protovalidate's inverted-range disjunction), `in`/`not_in`,
  `finite`;
- **string**: `const, len, min_len, max_len, len_bytes, min_bytes, max_bytes,
  pattern, prefix, suffix, contains, not_contains, in, not_in` and the
  well-known formats `email, hostname, ip, ipv4, ipv6, uri, uri_ref, address,
  uuid, tuuid, ip_with_prefixlen (+v4/v6), ip_prefix (+v4/v6),
  host_and_port`;
- **bytes**: `const, len, min_len, max_len, prefix, suffix, contains, in,
  not_in`;
- **bool** supports `const`. **Enum** rules `const, defined_only, in, not_in`
  compare `.toInt32` with the relevant protobuf enum numbers.
- **repeated**: `min_items, max_items, unique`, and scalar `items` rules as
  `∀ v ∈ x, …`; **map**: `min_pairs, max_pairs`, and scalar `keys`/`values`
  rules quantified over `x.keys`/`x.values`;
- **`required`**: explicit-presence fields are *unwrapped* — the validated
  field drops its `Option` (validate reports `required` on `none`, `toBase`
  re-wraps with `some`); implicit-presence fields gain a non-zero rule;
- **`ignore`** drops both the checks and their proof requirements for
  `IGNORE_ALWAYS`, including ignored item and map rules.
  `IGNORE_IF_ZERO_VALUE` becomes a zero-escape disjunct
  (`{ x : String // x.isEmpty ∨ (x.isEmail) }`) with a fast path in validate.

Equal endpoints accept only the shared endpoint if both bounds are inclusive.
If either bound is strict, the range is empty. Only a lower bound greater
than the upper bound selects the outside range.
Range IDs preserve the operators, for example `int32.gte_lt`.
The `cel_expression` shorthand uses the expression as its rule ID.
The frontend decodes all 181 built-in predefined annotations from `validate.proto`.
It checks `buf.validate.predefined` before skipping ignored fields. Generation
rejects populated user-defined rule extensions and unknown rule fields anywhere
in an annotation, including nested item, key and value rules.

Both `string.pattern` and literal CEL `matches` use the
[verified regex engine](#regex-assurance). The empty string has its own
violation ID for formats that forbid it, such as `string.uri_empty`. This
applies to explicitly present fields, repeated items, map keys, and map
values. The empty URI reference is valid.

The `email/hostname/ip/uri/...` formats are real implementations in
`Protovalidate.Cel.Format` following protovalidate's grammars, differentially
tested at Lean compile time against protovalidate's own conformance suite (see
[format assurance](#format-assurance)).
`timestamp('...')`/`duration('...')` literals fold to
`Cel.Timestamp.mk`/`Cel.Duration.mk` constants at codegen time. The Lean
runtime supports RFC 3339 and duration parsing and guarded timestamp and
duration arithmetic.

The generated `Order` in `examples/shipping/` applies these guards in the
field refinements.

```lean
structure Order where
  /-- CEL: `this.size() == 8` (id.len); `this.startsWith('ord-') || ...` (id.prefix) -/
  id : { x : String //
    (if h : x.size < 9223372036854775808 then x.size = 8 else False) ∧
    (x.startsWith "ord-" ∨ x.startsWith "ORD-") }
  status : String
  tracking : Option String
  /-- CEL: `this.size() > 0` (items.nonempty) -/
  items : { x : Array shipping.v1.Valid.Item //
    (if h : (x.map shipping.v1.Valid.Item.toBase).size < 9223372036854775808 then
      (x.map shipping.v1.Valid.Item.toBase).size > 0 else False) }
  /-- CEL: `this >= 0 && this % 100 == 0` (discount.range) -/
  discount_cents : Option { x : Int64 //
    x ≥ 0 ∧ (if h : Cel.modOk x 100 then x % 100 = 0 else False) }
  labels : Std.HashMap String String
  payer : Option (shipping.v1.Valid.Order.payer_Type)  -- validated sum: customer_id min_len
  /-- `this.status == 'SHIPPED' ? has(this.tracking) && this.tracking != '' : true` (order.tracking) -/
  order_tracking : status = "SHIPPED" → tracking.isSome ∧ (tracking.getD "") ≠ ""
```

Note the composition rules visible above: message fields recursively use the
*validated* variant when they carry no field rules; repeated-message fields
with list rules refine the **array of validated elements** (structural rules
like `size()` compose with per-element validation); optional constrained
fields refine inside the `Option` (protovalidate evaluates rules only when
set); constrained oneofs use validated sums with refined constructor
payloads (unconstrained ones ride along as the base sum); message-level rules
become Props over the (refined) sibling fields — the CEL ternary idiom
`c ? p : true` lands as the implication `c → p` when both parts are total.

## cel2lean

The CEL → Lean expression converter used by the code generator is also
usable standalone:

```
$ bazel run //cmd/cel2lean -- 'this.size() <= 100 && !this.contains("bad")'
((if h : x.size < 9223372036854775808 then x.size ≤ 100 else False)) ∧ (¬Cel.contains x "bad")

$ bazel run //cmd/cel2lean -- -var s -json 'this == "" || this.isEmail()'
{"kind":"prop","lean":"(s = \"\") ∨ (s.isEmail)","prec":30,"source":{"depth":3,"expr":"(.call \"_||_\" none [(.call \"_==_\" none [(.ident \"this\"), (.literal (.string \"\"))]), (.call \"isEmail\" (some (.ident \"this\")) [])])","original":"this == \"\" || this.isEmail()"},"var":"s"}
```

The Lean CLI and the plugin share a parser, type checker, and lowering
pass. The parser retains the original CEL calls and selection tree and
expands the supported comprehension forms during checking. `-batch` reads
typed TSV rows. It parses the type column with Lean's built-in syntax and
core notation, preserving expressions such as `Prod Int64 (Int64 × Int64)`
and `Array (Prod Int64 «end»)`. The output module resolves the names. For example,
`duration` can name a message, `Cel.Duration` names the time interval type,
and `dom=duration` supplies the protobuf kind for a type alias.

`-json` reports the source, Lean expression, result kind, precedence, binder
and any warnings. Its `regexes` array lists distinct literal patterns in
sorted order for both forms of `matches`. For example, `-json true` reports
`"kind":"bool"` and `"lean":"true"`.
The same executable is available as `.lake/build/bin/cel2lean`. The
`//Test:cel_corpus_test` gate compiles 2,649 typed corpus expressions and
checks the 100 original standalone propositions for definitional equality
against their reference translations. The printer may use different
parentheses or explicit type annotations.

### Standalone and descriptor-aware translation

The standalone CLI takes a CEL expression and an optional binder name. Its
output relies on Lean to elaborate expressions against the types in scope.
The protoc plugin also supplies descriptor-derived field and presence views
and scalar types. It recognizes bare Boolean predicates such as `this.enabled`
and `!this.disabled`, checks numeric widths, projects enum numbers, and
resolves map keys during generation.

- Integer literals can stay polymorphic (`this >= 1` → `x ≥ 1`).
- Single-expression mode uses the protobuf generator's field names and
  default getters. For example, `has(this.encode.decode)` becomes
  `x.encode_D.has_decode_`. Batch mode resolves each field against the
  actual Lean type. A product exposes `fst` and `snd` directly. Map
  selections retain the literal key.
- `size` and `matches` accept both global and member calls. String methods
  such as `startsWith`, `endsWith`, and `contains` require a receiver.
- Lean reports type errors for expressions that reach elaboration with
  unresolved names or incompatible operand types.
- In batch mode, `dyn` on either operand defers scalar equality to CEL.
  For example, `dyn(1) != 'a'` is true, while `1 != 'a'` fails type checking.
- Unary `!` requires a known Boolean. Unary `-` requires a signed integer or
  floating-point value. In batch mode, `field=enabled:bool` supplies the
  type for `!this.enabled` when no protobuf descriptor is available.
  Hints follow nested collections. For example, `field=items[].enabled:bool`
  applies inside `this.items.all(i, !i.enabled)`. Either `[]` or `[*]` can
  describe an array element. A hint such as `field=items[*].qty:int32`
  also checks the range of integer literals compared with `this.items[0].qty`,
  including list members and map keys.
- In batch mode Lean resolves unhinted numeric fields at their CEL widths
  before arithmetic and comparisons. For example, two `Float32` projections
  are widened to `Float` before addition. Widening follows every `some`
  in an optional operand. Equality treats `none`, `some none` and
  `some Cel.Scalar.null` as CEL null, including inside products, lists and maps.
  Testing membership of `dyn(null)` or comparing a value with a literal
  null only needs a null test, even for records without an equality instance.
  Collection operations follow each `some` to its receiver. For example,
  `size(this)` returns zero on `some #[]` and raises an evaluation error
  on `none`. The error survives negation and can be absorbed by `|| true`.
  A hint such as `field=fst[]:int32` also permits an optional array or
  optional elements. For example, `[this.fst][0].exists(v, true)` is false
  for `some #[]` and raises an evaluation error for `none`. A conditional
  that selects an absent Boolean likewise raises an error when used as
  a predicate. In a typed Boolean literal such as `[false, (true ? i : false)]`,
  the conditional must supply a Boolean. An absent `i` fails the list
  construction, as it does for a missing `*bool` in CEL-Go. The same rule
  applies to map values. With either hint spelling (`[]` or `[*]`),
  `dyn([false, (true ? i : false)])` stores and counts a CEL null.
  Its CEL-Go counterpart uses a dynamic list with a null element.
  Concatenating `[this.fst] + [[1]]` preserves an absent field as the first
  element. Enum arrays preserve nulls and compare present elements by
  their protobuf number, including after `map` or `filter` and when
  searching for a whole array with `in` or `contains`. For `unique()`,
  a known enum value and an unknown value with the same number are duplicates.
- For a map, `[]` describes the key and `[*]` the value. Supplying both
  paths identifies a map even when their types coincide. A value hint
  alone, such as `field=by_name[*].qty:int32`, suffices for string-key
  lookups like `this.by_name.k.qty` and presence tests like `has(this.by_name.k)`.
  Membership and comprehensions still use keys. With just `[*]`, the
  checker enforces literal bounds on indexed reads. Use `[]` to also
  enforce the iterator's storage bounds. For example, a map with
  `Int32` values can have `Int64` keys. Lean resolves arithmetic, ordering,
  conversions and membership on the actual keys or elements. For example, `k + k`
  widens a `UInt32` key to `UInt64` and concatenates a string key with
  itself. Equality compares arrays in order and maps by key at each
  nesting level. A map and a list compare unequal, even under `dyn`.
  Mixed scalar literals such as `dyn([1, 'x'])` retain the CEL type of
  each element through iteration, conversions and null tests. Products
  compare component by component even with `nodec`, which only omits the
  generated `Decidable` check. They differ from both `[]` and `{}`. A record
  needs a `Cel.CelEq` or `BEq` instance for Lean to elaborate the comparison.
  For `def` aliases, an explicit `Cel.CelEq` overrides inherited equality. `BEq` is the fallback.
  Floating-point equality follows IEEE semantics, so NaN differs from
  itself and the two signed zeros compare equal.
- With a hint like `field=fst[*].fst:int64`, Lean checks whether the
  iterator actually has a field named `fst`. A product element exposes
  that field. On a scalar map key, `has(dyn(k).fst)` is false and reading
  `dyn(k).fst` raises a CEL evaluation error. An enclosing `|| true` can
  absorb the error. Negation and null tests preserve it. Comparing
  `k == 'x'` elsewhere in the predicate leaves this field lookup unchanged.
  Dynamic selection unwraps optional receivers and looks up map keys
  using the original field spelling. For example, `dyn(k).encode` reads
  the key `"encode"` on a map and the projection `encode_` on a generated
  structure. A present map entry whose value is null still satisfies `has`.
  A batch field hint supplies the value type. Reads use a generated
  default getter when available. For example, absent `Order.tracking`
  reads as `""` and fails `has(this.tracking)`, with or without a hint.
  An ordinary Lean field without a getter retains its `Option` value,
  so `none` compares equal to `null` even after storage in a list or map,
  indexing, or iteration. Adding `'x'` to an absent `Option String`
  raises a CEL error, while adding it to absent `Order.tracking`
  yields `"x"`. For presence, `has` uses the
  generated accessor or checks the outer `Option` (including aliases).
  Accessors must be methods with the expected receiver and result types.
  Sibling fields named `has_v` or `vD` do not change how CEL reads `v`.
  Plain product fields without an `Option` are always present.
  Scalars and sequences expose no implementation fields. For a list,
  `has(dyn(this).toList)` is false in batch mode. CEL-Go v0.29.2 treats
  the field name as an invalid list index and returns an error, so
  negating this test can give a different result.
- Map literals accept string, Boolean, signed integer and unsigned
  integer keys. Single-expression mode rejects keys of unknown type,
  including `[][0]` when no other expression supplies its type. Comparing
  two unresolved values with `<` alone supplies no concrete key type.
  In batch mode the predicate checks keys against their actual Lean
  values, even when a null test discards the map. A field hint cannot
  make an absent `Option` a legal key.
  The Lean source semantics and runtime treat signed and unsigned keys
  with the same exact integer value as one key. The last entry supplies
  both the key seen by iteration and its value. For example, inserting
  `1` and then `1u` leaves one entry, accessible through either key.
  CEL-Go v0.29.2 can keep those two entries separate in a dynamic literal.
  It can also accept other dynamic keys such as nulls, doubles, lists
  and maps, or report a Go hashing error for byte strings.
  Batch predicates treat inadmissible keys as CEL type errors at construction.
  Integers supplied as `Cel.LiteralKey` or `Cel.Scalar` must fit their
  signed or unsigned 64-bit domain. An invalid tag causes an evaluation
  error for both `==` and `!=`. Map iteration checks keys and values before
  running the comprehension body. These checks follow nested collections,
  options, products, the active branch of a sum and record fields.
  They skip the protobuf runtime's storage for unknown wire fields, where
  the keys are field numbers. Maps in declared fields still undergo validation.
  Batch output uses `cel_map_keys%` to derive local `Cel.MapKeys` instances
  for records and ordinary inductive types. It checks the fields of the
  active constructor. Indexed types, dependent payloads and recursive
  types containing checked data need an explicit `Cel.MapKeys` instance.
  Fields still use their own alias instances when the record supplies its validator.
  Ordinary Lean `def` aliases use the underlying type's null and empty
  tests. For example, an optional map set to `none` equals `null`, while
  `some {}` equals `{}`. Malformed entries fail both tests, even under negation.
  An empty map contains no keys to validate. For example, a batch input
  of type `Std.HashMap ByteArray Bool` compares equal to `{}` when empty.
  A stored byte key makes comparison, iteration, uniqueness, `size()`,
  `in` and `has()` fail, including under negation.
  Sequence membership checks the searched value even for an empty sequence.
  `unique()` checks every element, including a singleton.
  Packing a map into a mixed collection propagates that error. An absent
  optional map still represents CEL `null`.
  Looking up a byte string in a legal map gives a miss under Lean's
  source semantics, as it does for a native typed Go map. A CEL-Go map
  literal can instead report a hashing error for that lookup.
- Map membership and indexing require an exact key in both the source
  semantics and the generated predicate. Batch queries use the actual type
  of an unhinted or dynamic probe even when the map type is known. A miss
  makes `in` false and raises a missing-key error for indexing. A double used as an
  integer key must be integral and in range. Sequence membership uses CEL
  element equality, which rounds integers to binary64 when comparing with
  doubles. Thus `dyn(9007199254740992.0)` matches the sequence element
  `9007199254740993` but misses the same integer as a map key.
  Batch maps use the underlying key identity through `def` aliases and
  any number of `Option` wrappers, so `some k` matches `k`. Indexing and
  field selection validate stored keys and nested values just like
  `size()`, `in`, `has()`, packing and equality. A stored `none` key or an
  out-of-range integer tag causes an error even if another entry matches.
  Negation preserves that error. An optional probe uses its contained key.
  A null probe misses, and an out-of-range integer tag fails evaluation
  even against an empty map. For an absent optional map, `has` returns false.
- A conversion such as `double(k)` checks string keys for valid input and
  overflow even if the indexed value is numeric. A failed conversion remains
  an error under negation or a null test. `bytes(k)` encodes a string as
  UTF-8 and preserves an existing byte sequence. For a batch operand whose
  type is known only to Lean, `Cel.Conversion.convert?` checks both the
  overload and its input. For example, `bytes(dyn(k)) != null` fails on
  an integer key even though the predicate discards the converted value.
  The same rule applies to concatenation and iteration. An empty list is
  an identity for list concatenation, and a comprehension requires a list
  or map even when its body is constant.
- `timestamp` and `duration` parse strings and accept values of their own
  type. Batch predicates also accept signed Unix seconds for
  `timestamp` within the protobuf timestamp range, as CEL-Go does.
  For a protobuf duration input, batch CEL combines seconds and nanoseconds
  and clamps the total to the signed 64-bit range, matching CEL-Go's
  `AsDuration()`. Conversion, comparison and arithmetic use that value.
  For example, 9,223,372,036 seconds and 854,775,808 nanoseconds give
  `int(d) == 9223372036854775807`. The string conversion formats the
  clamped duration in floating-point seconds. Inputs at or beyond the
  upper and lower limits yield `"9223372036.854776s"` and
  `"-9223372036.854776s"` respectively. Parsing a duration string or
  computing a result outside the range raises an evaluation error.
  Standard protobuf duration rules compare the full nanosecond totals.
  `Cel.Timestamp` is a protobuf `google.protobuf.Timestamp`, which stores
  only UTC seconds and nanoseconds. Parsing applies the input offset and
  formatting always uses UTC. For example, `1970-01-01T01:00:00+01:00`
  and `1970-01-01T00:00:00Z` describe the same instant and both format
  as `1970-01-01T00:00:00Z`. CEL-Go's `time.Time` can retain the input
  offset in its location, so its formatted text can differ for that instant.
- Batch expressions also support `isFinite()`, `trim()` and `lowerAscii()`.
  The string operations trim Unicode whitespace and lowercase ASCII letters,
  respectively. The validator and source certificate compiler reject these
  three extensions.
- Standalone batch predicates can transform map keys with `map` and
  `filter`. The order comes from the Lean map and is unspecified. Use
  order-independent predicates. The certificate compiler supports these
  transforms on statically empty maps.

The code generator wraps the translated proposition in `{ x : T // … }`.

### Mapping

| CEL | Lean | note |
|---|---|---|
| `&&` `\|\|` `!` | `∧` `∨` `¬` | Props; `&&`/`\|\|` chains flattened |
| `==` `!=` | `=` `≠` | Total propositional operands use `↔` or its negation. Floating operands use `Cel.floatEq` or its negation. Timestamps and durations use `BEq` on total nanoseconds, ignoring unknown fields. |
| `<` `<=` `>` `>=` | `<` `≤` `>` `≥` | `Cel.floatOrderOk` guards ordered double comparisons against NaN |
| Enum comparisons | `e.toInt32 = n`, `e.toInt32 < n`, … | Descriptor-typed enum operands use their protobuf numbers |
| `e in c` | `Cel.containsBy` or `Cel.InMembership.search? c e` | Sequences use element equality. Maps use exact key lookup. Scalar receivers, including strings, give a type error. |
| `+ - * / %` | `+ - * / %` | `+` on strings/bytes/lists via `Add` shims; int/uint ops carry `Cel.addOk`-style overflow guards (see below) |
| `c ? p : true` | `c → p` | For total operands, `c ? p : false` also becomes `c ∧ p` and `c ? true : p` becomes `c ∨ p`. |
| `c ? a : b` | `if c then a else b` | Only the selected branch contributes errors. Translation rejects unresolved or incompatible branch types, including nested collection elements and map keys, even through `dyn`. |
| `'lit'`, `b'lit'`, `123`, `1.5`, `null` | `"lit"`, `ByteArray.mk #[0x6c, 0x69, 0x74]`, `123`, `Float.ofBits 0x3ff8000000000000`, `none` | A standalone `null` prints as `none`. Collections store nulls as `Cel.Source.Compiler.NullValue`. A null test checks the selected branch and retains its lookup guards. An unset protobuf message field yields its default instance. Use `has(this.child)` to test presence. |
| `[1, 2]` / `{'k': v}` | `#[1, 2]` / `Std.HashMap.ofList [("k", v)]` | repeated fields are `Array` |
| `this` / `this.f` / `l[i]` | binder / `x.f` / guarded `(l[i]?).get h` | binder auto-renamed on collision; indexing guarded by `isSome` (CEL errors out of range) |
| `size(e)`, `e.size()` | `e.size` | Guarded by `e.size < 9223372036854775808`. String size counts Unicode code points. |
| `contains` | `Cel.contains`, `Cel.containsBy` or `Cel.ContainsReceiver.contains?` | Standard CEL supports string substring search. The project also supports byte subslices and sequence elements. Maps do not support this method. |
| `startsWith` `endsWith` | `.startsWith` `.endsWith` | + `ByteArray` shims |
| `matches(e, r)`, `e.matches(r)` | `Cel.regexMatch e r` | Generation checks the literal and the kernel verifies its admission into the RE2 subset. |
| `has(e.f)` | `e.has_f` or a descriptor-derived presence check | Explicit presence uses `.isSome`. Map-key presence checks `(m["key"]?).isSome`. |
| `l.all(v, p)` / `l.exists(v, p)` | `∀ v ∈ l, p` / `∃ v ∈ l, p` | `v` binds only in the body, even when named `this`. |
| `l.exists_one(v, p)` | `l.countP (fun v => decide p) = 1` | Counts duplicates and propagates errors. Nested tests can share the result via `Cel.existsOne`. |
| `l.map(v, e)` / `l.filter(v, p)` | `l.map (fun v => e)` / `l.filter (fun v => decide p)` | Three-argument `map` filters before mapping |
| `l.unique()` | `Cel.uniqueBy (fun a b => a == b) (Cel.toList l)` | Decidable pairwise distinctness. Known enum and `float` elements compare through `.toInt32` and `.toFloat`. |
| `isNan` `isInf` | `.isNaN` `.isInf`/`.isInfSign` | |
| `isEmail` `isHostname` `isUri` `isUriRef` `isIp` `isIpPrefix` `isHostAndPort` | `.isEmail` ... | real grammars in `Cel.Format` (HTML-standard email, RFC 1034, RFC 4291 + RFC 4007 zones, RFC 3986 + RFC 6874, CIDR) |
| `int() uint() double() bool()` | `Cel.toInt` / `Cel.toUInt` / `Cel.toDouble` / `Cel.toBool` | Partial conversions add definedness guards. String literals passed to `double` fold to binary64 bits or a failing guard. |
| `string(e)` / `bytes(e)` / `dyn(e)` | `Cel.toString e` / `e.toUTF8` or `e` / `e` | Batch conversions use `Cel.Conversion.convert?` for runtime dispatch, including UTF-8 validation for bytes |
| `timestamp(e)` / `duration(e)` | `Cel.Timestamp.mk s n` / `Cel.Duration.mk s n` for literals | Runtime parsing checks definedness. `string(timestamp(e))` emits canonical UTC RFC 3339 ending in `Z`. |
| Free `now` | Code generation error | Validators have no evaluation timestamp |

Emitted propositions are **`Decidable`** end to end (asserted by the test
corpus), so runtime validation can construct subtype values by deciding the
refinement after decoding.

### Semantic notes

An erroring CEL rule is **not satisfied**. Generated predicates enforce the
definedness checks listed below. Boolean composition retains separate true
and false predicates so errors can be absorbed by a deciding operand without
becoming false values under negation. Nested tests share an `Option Bool`
result to avoid duplicating fallible expressions. For `all`, a false result
wins over an error. For `exists`, a true result wins. Source certificates
relate emitted predicates to evaluation of the original CEL syntax.

List and map literals require defined elements, keys and values. Nested
fallible `map` and `filter` expressions share an `Option (List α)` result.
An error while building the list propagates to every consumer, even `size`.
Three-argument `map` evaluates its transform only on selected elements.

- **Null comparisons** retain the evaluation guards of both operands.
  For example, `[null][0] == null` is true and `[null][1] == null`
  produces an indexing error. The checker validates the whole expression
  before simplifying a comparison with a literal or computed null.
- **Integer division/modulo** carry `Cel.divOk`/`modOk` guards rejecting zero
  divisors and signed-minimum/minus-one overflow. In the admitted range the
  fixed-width operations truncate toward zero, matching CEL.
- **`int()` conversions** carry `Cel.toIntOk` guards rejecting malformed decimal
  strings, out-of-range integers, NaN, infinities, and out-of-range doubles.
  Decimal strings accept optional signs. Descriptor-known protobuf floats
  widen to double before conversion.
- **`uint()` and `bool()` conversions** check their input domains. Unsigned
  conversion rejects negative values and values above the 64-bit range;
  Boolean string conversion accepts only the CEL Boolean spellings.
- **Overflow**: CEL integer arithmetic is 64-bit and errors on overflow.
  Every translated `+`/`-`/`*`/unary `-` on error-capable types carries a
  `Cel.addOk`/`subOk`/`mulOk`/`negOk` side-condition computing the exact
  result in unbounded `Int`/`Nat` and demanding the CEL domain, discharged as
  `if h : Cel.mulOk x 2 then … else False` — overflow falsifies the
  proposition. Where the plugin resolves the operand's proto type (see
  *descriptor-aware numerics* below) the arithmetic is **lifted to CEL's own
  width** first — an `int32` field's `this * 100` emits `x.toInt64 * 100`
  under `Cel.mulOk x.toInt64 100` — so the guard is exactly CEL's condition
  and an intermediate outside the 32-bit range is not an overflow, matching
  CEL. Division and modulo widen too, so `int32Min / -1` follows CEL semantics
  instead of wrapping as `Int32`. Comprehension binders and indexed elements
  are typed too (see below), so this reaches inside `all`/`exists` bodies;
  only values with no proto type at all (free identifiers) fall back to the
  operand's own Lean type, where `Int32`/`UInt32` operands demand the 32-bit
  range — conservatively stricter than CEL, sound but not exact.
  Size arithmetic checks that the size fits in signed 64 bits and then uses
  `Int64`, including negative differences. Arithmetic on literals and
  numeric conditional branches retain the CEL domain (`Int64`, `UInt64`
  or `Float`). The generator checks constant integer overflow. Timestamp
  and duration arithmetic check the CEL range. Concatenation is unguarded.
- **Descriptor-aware numerics**: Lean silently wraps an out-of-range literal
  (`(3000000000 : Int32)` elaborates to `-1294967296`), so the plugin
  range-checks literals inferred at the field's width and **rejects the rule
  at generation time** for an out-of-range literal with a source-located
  error naming the field's Lean type and bounds. This covers `this` in a
  scalar field rule, `this`-rooted select paths in message rules (including
  map-selection leaves and enum ints, which CEL compares as `int32`), and
  custom CEL on `repeated.items`/`map.keys`/`map.values` elements; it also
  rejects negative literals against unsigned fields. Literals meeting a
  *widened* arithmetic result are checked at 64-bit width instead, so
  `this * 10000 <= 5000000000` on an `int32` field is accepted — the product
  is `Int64`. The same typing makes mixed-width comparisons elaborate
  (`this.small < this.big` across `int32`/`int64` widens the narrower side).
- **Container elements are typed**: a path may descend into a container, so
  the value a comprehension binds (`this.all(v, …)` — a repeated field's
  elements, a map's keys) and the value indexing yields (`this.items[0]` — an
  element, a map's value) carry the same descriptor typing a named field does.
  Numeric list literals retain CEL's `Int64`, `UInt64`, or `Float` element type.
  Conditionals and collection literals retain the descriptor paths of every
  alternative. Equality and membership widen numeric elements recursively
  through lists and maps, so `[[4294967296u]]` cannot match `[this]` when
  `this` is a repeated uint32 field containing just zero.
  Paths compose through binders, so `this.all(o, o.lots.all(n, n > 3e9))` is
  range-checked at the innermost element's type. Only free identifiers lack
  descriptor typing.
- **Indexing**: CEL errors on an out-of-range index or missing map key, so
  `l[i]` / `m['k']` translate to `(l[i]?).get h` under a pending
  `(l[i]?).isSome` guard. Dynamic unsigned and double list indices must
  convert losslessly to signed 64-bit positions. Integer-keyed maps accept
  dynamic signed, unsigned and double keys that convert losslessly to the
  protobuf key type. The lookup checks a double's exact value before narrowing
  it, so integer keys above 2^53 stay distinct. Fractional and out-of-range
  keys take the same error path as missing keys.
  Separate guards track successful true and false evaluation. Negation swaps
  those predicates. Boolean equality requires two successful values, and
  conditionals evaluate only the selected branch. The validator generator
  reports a source-located error if a lookup proof would escape its binder.
- **Enums work as ints**: the plugin resolves every `this` path against the
  descriptors, so enum-typed values (field rules, message-rule leaves,
  repeated/map element rules) render through the generated enum's `.toInt32`
  view, matching CEL's enum-as-int semantics — including enum values a
  comprehension binds or indexing reaches (`this.tier_history[0] >= 1`), under
  the index guard. Standard enum rules also compare numeric observations.
- **Map selection** becomes guarded key indexing, as in
  `this.labels.priority`. A missing key is a CEL error.
  `has(this.labels.priority)` checks for key presence at any path depth.
- The CLI rejects free `now` and reports other free identifiers on stderr
  or in the JSON `warnings` field. It reserves the Lean spelling of each
  name before choosing binders. For example, `this == .x` becomes `x_1 = x`.
- **`float` fields are compared at double precision**, as CEL does. A proto
  `float` is Lean `Float32`, but CEL converts it to a double before any numeric
  operation, so a typed `float` value is emitted as `x.toFloat` wherever it
  meets a literal, another numeric field, or arithmetic. For `this <= 1.1`,
  Lean compares `x.toFloat` with `Float.ofBits 0x3ff199999999999a` under
  a `Cel.floatOrderOk` guard. Widening a `Float32` to `Float` is exact and
  preserves CEL's comparison against the double literal. Standard `float.*`
  rule bounds come from the descriptor as exact `Float32` values. The
  generator emits bit patterns for floating bounds, including infinities and NaN.
  `Cel.toString` formats floats through `Cel.Decimal.formatFloat`, which
  produces a shortest round-tripping decimal for finite values. String
  conversion with `double` accepts decimal and hexadecimal input. Malformed
  input and overflow produce a CEL evaluation error. Lean's binary64
  model has one quiet NaN (`0x7ff8000000000000`). Source literal
  interpretation, string conversion and negation use that representation
  while preserving signed zeros and infinities.

### Checked CEL fragment

The `pv_cel` elaborator builds a typed certificate for the expression it
reads from the generated rule. Each certificate relates a Lean predicate
to `Cel.Source.eval native depth environment ast`. The original operators,
literals, selections and comprehensions are preserved. Separate predicates
describe successful true and false results, so evaluation errors survive
negation and can be masked only as allowed by CEL.

The checked operation bridges cover:

- Boolean composition, negation, conditionals, checked integer arithmetic,
  numeric comparisons, IEEE double arithmetic, and scalar conversions;
- strings, bytes, bounded sizes, literal-pattern regex matching, and the
  supported format predicates;
- homogeneous sequences, checked indexing, scalar membership and uniqueness,
  `all`, `exists`, sequence `map`/`filter`, and `exists_one`;
- map construction, keyed lookup, presence, membership, size, `all`, and
  `exists`;
- descriptor-backed field selection and presence, including nested optional
  and oneof fields, enum numeric observations, and protobuf defaults;
- timestamp/duration parsing and ordering, with an explicit observation of
  `now`.

The list proofs project arrays to lists recursively for concatenation,
membership, and receiver-style `contains`. They cover nested strings, booleans,
bytes, and numbers, including comparisons between signed and unsigned elements.

Map construction carries an entry-permutation witness. Lookup, membership,
size, quantified predicates, and whole-map equality use proved
order-independent observations. Maps may have different key and value types
when the compiler can compare the corresponding keys and values recursively,
including mixed numeric widths. The checker also accepts `map`, `filter`,
and `exists_one` over statically empty maps. The compiler proves that
successful evaluation yields no keys and preserves any failure in the
receiver, including a failed condition. A floating-point query can constrain
an empty map to use integer keys without changing the query's numeric type.

Conditional message and null branches can be tested against `null`.
The projection laws distinguish a missing protobuf message, which selects
a default object, from a CEL null literal.
Message equality and timestamp or duration arithmetic and formatting still
lack compiler bridges. A missing bridge fails generation or Lean certificate
elaboration before a preservation theorem can be produced.

Both `pv_cel` and the standalone `derive_cel` command compose the same Lean
certificate constructors. Standalone theorems and authorization policy
fields retain explicit guards for simple negations in their public types.
Generated validators can share those guards through an `Option Bool`
result. The kernel checks the true, false and error
equivalences in `Cel.Source.Certified` and the acceptance theorem obtained
by projection. The proof modules are imported at the meta stage.

The input boundary includes CEL parsing, descriptor interpretation and
serialization of the syntax. The general theorems name contracts for
native scalar operations, recognizers, parsing, formatting, clock access
and descriptor lookups. No contract assumes agreement on a whole rule.

`Cel.Source.Compiler.floating_nonvacuous` constructs a joint witness for
the floating-point contracts without hypotheses. The kernel checks that
Lean's binary64 model satisfies the exact-ratio comparisons and guarded
integer conversions. `Cel.Source.Compiler.floating_contracts` also lets a
caller install this interpretation while retaining its other native operations.

`Cel.Source.Compiler.joint_nonvacuous` supplies a simultaneous witness
for those numeric contracts, the recognizers, time parsing, clock, field
defaults, and source bindings. `defaults_nonvacuous` instantiates the
nested field observations used by the certificate fixtures.

Standard timestamp and duration bounds compare total nanoseconds. Their
schema correspondence applies to the native observations in the theorem;
it does not supply a global well-formedness assumption for WKT values.

`//cmd/sourcecert:certificates_assurance` checks arbitrary-input certificates
and audits their dependencies and selected exact statements. These include
signed subtraction, conditional literals wider than 32 bits, and error
propagation in list and map literals and `map` comprehensions. For runtime
differential coverage, `//Test:lean_semantics_test` and
`//Test:semantic_corpus_test` check the same 313 frozen outcomes using Lean
and CEL-Go respectively.

### Checked schema fragment

The Lean frontend constructs an ordered program for each standard rule
family. `Protovalidate.Schema.Standard.program_valid` proves it agrees
with the existing schema semantics on every subject of that family.
`Program.first_failure` relates the executable diagnostic to the first
failed check. `Schema.Check.Verified` packages the correspondence between a
predicate and its source rule. The elaborators compose these proofs through
field presence, ignore policies, oneofs, nested messages and collections.
`Test/CompiledValidator.lean` shows the building blocks on a small validator.

For every generated validator, `M.schema_preserves` proves
`M.ValidPred b ↔ M.schemaRules.Accepts native (M.schemaValue b)` under
the named contracts. The source rules retain the original field descriptors,
standard annotations and CEL syntax independently of predicate lowering.

**Discharged assumptions.** `M.schema_verified time b` proves that same
equivalence with `M.schemaBackend time`, for arbitrary `time` and `b`.
The backend supplies concrete primitive implementations and a lookup table
covering the full dependency graph. The kernel reduces each default lookup,
including both module-local observations of `Location` in `Route`.
Enum zero values reduce across module boundaries. `SchemaDefaults` carries
only field lookup laws.

A nested type named `SchemaDefaults` or starting with `schema` reserves
that name for the protobuf type. The generator groups the parent's schema
declarations under a fresh namespace, such as `M.schema.schema_verified`.
Nested types whose names match built-in validator operations instead get
a fresh suffix in the `Valid` namespace, such as `Valid.M.validate_1`.

The fragment covers scalar bounds and membership, strings, bytes, enums,
timestamp/duration bounds, required and optional presence, ignore policies,
oneofs, nested messages, repeated elements, and map keys and values. CEL rules
use the checked fragment above. Recursive validated types and unsupported
standard annotations are rejected during generation.

`M.validate_source_sound` and `M.validate_source_complete` connect the
executable validator to this source meaning under the named native contracts.
These guarantees concern decoded message observations, not protobuf decoding
correctness.

## Codegen semantics and limitations

- Field rules apply to `this` = the field value: whole array/map for
  repeated/map fields, the unwrapped value for explicit-presence fields
  (checked only when present, matching protovalidate).
  Repeated validated messages expose their base view to CEL. This restores
  presence information for required fields during iteration and indexing.
- Validated fields that would collide with a generated declaration get a
  fresh name, for example `field_validate` for a protobuf field named
  `validate`. The base field and CEL paths keep the original name.
- Message rules may reference sibling fields (`this.f`) and nested paths
  with CEL's value semantics. Optional heads use generated base-value views;
  nested paths use descriptor-derived storage matches and presence guards.
  Missing message ancestors yield the terminal field's protobuf default.
  Field rules, comprehension variables and indexed elements use the same
  scalar defaults and preserve the separate presence test for `has`.
  `this.tracking` over an optional scalar reads as `(tracking.getD "")`. Refined plain
  fields become `f.val`, so the Prop states exactly what the structure
  carries. For implicit `float` and `double` fields, `has(this.f)` tests
  `f.toBits != 0`. Negative zero is present and positive zero is absent.
  The numeric checks for `required` and `IGNORE_IF_ZERO_VALUE` treat both
  signs as zero. Other presence tests use `isSome` for explicit presence,
  non-default for other implicit scalars (`!f.isEmpty`, `f != 0`, non-zero
  enum number), non-empty for repeated/map,
  a case test (`o.any (· matches .member _)`, or `o matches .member _` for
  required oneofs) for oneof members, and `true` for `required` fields —
  so a message rule like `has(this.refund_iban) ? has(this.iban) : true`
  becomes an implication between case tests across oneofs. *Value* access to
  oneof members follows CEL's value-or-default semantics through generated
  `<member>_or_default` accessors (returning the base payload, the member
  type's zero value when the case is inactive): `this.iban.startsWith('DE')`
  on a required oneof lands as `method.iban_or_default.startsWith "DE"`.
  Nested `has()` combines ancestor presence with the terminal field's case,
  `isSome`, non-empty, or non-default test.
- Oneofs with constrained members generate a **validated sum type** whose
  constructors carry the refined payloads:
  `| iban : { x : String // x.size ≥ 15 ∧ x.size ≤ 34 } → Payment.method_Type`,
  with case-wise `validate`/`toBase`; unannotated message members embed the
  member type's validated variant. `(buf.validate.oneof).required` unwraps
  the `Option` (validate reports `required` on an unset oneof). `required` on
  an individual member is ignored because the active case already implies
  presence. The generated module lists these members in a translation note
  unless the field specifies `IGNORE_ALWAYS`.
  Unconstrained oneofs use the base sum.
  Every real oneof additionally gets per-member `<member>_or_default`
  accessors (on the validated sum, or extending the base sum's namespace for
  unconstrained oneofs), shaped to the field: bare-sum dot form for required
  oneofs, `Option`-taking otherwise.
- A message whose validated variant would be recursive (through validated
  message fields) is rejected at generation time — Lean structures cannot be
  recursive.
- Cross-target validated references work through `valid_deps` (paired with
  `proto_deps` on the base `lean_proto_library`): message fields typed by
  another target's protos use that target's validated variants, and
  violations surface through the embed. Map values always keep base types.
  Each consumer emits local observations and `Reflect` instances for base-only
  types, including those reached through an imported validator. Multiple
  paths to the same type share one local instance.
  Bazel passes module names and visibility along the import graph.
  The generator computes each owner's observation requirements from the
  transitive descriptors. The only generated files are Lean sources.
  An imported child that requires validation must have a `valid_deps` entry.
  A proto3 validator can read an unconstrained proto2 import. The declaring
  file determines presence, so `has` distinguishes an absent optional scalar
  from an explicitly stored zero, empty string, or `false`. A required
  scalar is present whenever its parent message is present, including
  when the scalar has its default value. Ordinary `google.protobuf`
  messages such as `DescriptorProto.ReservedRange` use the same rules.
  The pinned `grpc-lean` (`4f64dbc`) uses the Lean type's default for
  absent optional scalars, even with a proto2 `[default = ...]` annotation.
  In descriptor-free `cel2lean` batch mode, `has(this.req)` calls the
  generated `has_req` accessor. For a proto2 `required int32 req`, that
  accessor reports `false` at zero. The protoc plugin and its `pv_cel`
  certificates use the descriptor's `LABEL_REQUIRED` and preserve presence
  at zero, including after indexing or iterating over the parent message.
- Singular message fields with their own CEL rules refine the *base* message
  type (their CEL inspects base fields); element-wise validation composes
  automatically only for repeated-message fields.
- `google.protobuf.Timestamp`/`Duration` fields are supported end to end:
  grpc-lean maps their imports to the shared `Protobuf.WellKnown` module, and
  `Cel.Timestamp`/`Cel.Duration` *are* those generated types (comparisons,
  arithmetic, and `==` ignore unknown fields; propositional `=` on them is
  not decidable — use `==`/ordering in rules). Standard rules
  `timestamp.const/lt/lte/gt/gte` and
  `duration.const/lt/lte/gt/gte/in/not_in` lower like the numeric families;
  `lt_now`/`gt_now`/`within` and free CEL `now` are rejected because
  generated validators receive no evaluation timestamp.
- The regex engine rejects unsupported RE2 constructs (`(?i)` flags, `\b`,
  named classes) at parse time — such patterns would match nothing at
  runtime, which would be unsound under negation. See
  [regex assurance](#regex-assurance) for
  the layers that prevent it and their exact scope. `validate` reports the
  first violation (fieldPath, ruleId, message); `toBase` drops unknown
  fields.
- A field or authorization policy is limited to 64 checks. The field limit
  counts required presence or nonzero tests, each constraint on a repeated
  item, map key or map value, and each nested validator, including the
  separate check of repeated messages.

### Regex assurance

`Protovalidate.Cel.Regex` uses the pure-Lean Pike VM from
`CommonUtils.Pattern.Regex` for `string.pattern` and CEL `matches`. CEL counts
code points across the Unicode surrogate gap when checking class sizes.
`Cel.Regex.recognize_iff` proves that a match succeeds exactly when the
pattern has a grammar derivation within the resource limits and a matching
span of the input. Character classes denote unions of ranges, with a separate
proof for complements of overlapping intervals. The span semantics covers
anchors, arbitrary start positions and nullable repetitions. The proof covers
parsing, compilation and execution, including the VM's visited set and fuel.
`checked_iff` and `rejected_iff` separate unsupported syntax from a valid
pattern with no match.

The grammar shares lexical operations and resource accounting with the
parser. Agreement with Go 1.25.5 remains a differential test boundary.
The same Lean parser enforces the supported grammar at generation and
runtime. The elaborator proves admission of each literal by kernel
reduction. Unsupported syntax fails even under negation. The resource checks
bound rune allocation, tree height, repetitions and compiled program size.
They account for prefix factoring and cached sizes and may reject patterns
that a Go optimizer could simplify. Ambiguous mixed case-folding forms are
rejected because Go can change their matching behavior during factoring.

`//Test:cel_frontend_test` replays the recorded Go admission and probe
cases, including long inputs. `//Test:semantic_corpus_test` compares live
Go 1.25.5 compilation and matching on boundary cases. These comparisons
test compatibility with Go. The formal theorem is relative to the Lean
grammar and span semantics.

### Official conformance: the supported slice

`//Conformance:supported_slice_test` runs the official protovalidate v1.2.2
Go harness, fetched hermetically through Bazel, against a pure-Lean executor.
The executor decodes the harness envelope, dispatches a closed registry of
`Any.type_url` values to generated Lean decoders/validators, and emits the
official violation structure. The executor uses the actual violation’s field
path and rule ID to look up field names, numbers and types in the harness
`FileDescriptorSet`. Unresolved paths produce an error.
The executable supported slice consists of all
six cases in `standard_rules/bool`, compared with both
`--strict_error` and `--strict_message`; the expected-failure file is empty.
The upstream bool vectors exercise exact result classification, violation
count, field path, rule path, and rule ID. They do not supply expected
violation-message text or compilation/runtime-error cases, so the two strict
flags do not test those dimensions. This is a supported-slice gate, not a
claim of whole-suite conformance. Because the
upstream runner exits 0 when a suite filter matches nothing, the gate also
asserts the harness summary reports exactly six executed, passing cases; a
corpus bump that renames or empties the suite fails instead of passing
vacuously.

`//Conformance:registry_freshness_test` separately classifies every one of the
36 `.proto` files in the pinned official case corpus. It compares relative
paths across the main package and all four subpackages. It fails if upstream's
inventory changes, if the compiling source target is silently narrowed, or if
a case lacks a status/reason. The compiling set consists of `bool.proto` and
the generation-only `filename-with-dash.proto`.
`Conformance/corpus_registry.tsv` records the blockers for every other file:
single-constructor/oneof pattern generation, missing scalar wrapper WKTs,
protobuf `Int32` versus CEL `Int` coercions, and fixed-width/float numeric
literal and decidability gaps.

### Format assurance

`//Test:format_corpus_test` reads the 731 labelled examples in
`Test/format_corpus.tsv` during Lean elaboration. It checks the string
format predicates, including the IP prefix overloads, address disjunction
and UUID patterns. The labels come from the upstream conformance cases
`cases_is_*.go` and `cases_strings.go`. Refresh them with

```sh
bazel run //dev/oracle:formats -- "$(bazel info output_base)/external/protovalidate+" > Test/format_corpus.tsv
```

The corpus gives finite evidence for the format grammars. The separate
`//lean:format_laws_assurance` target pins the universal properties
`ipv4Value?_lt`, `ipv4Value?_length`, `isHostname_length`, `isPort_le`
and `isIp_version`. An accepted IPv4 address denotes a number below
`2 ^ 32`. Strict prefixes must equal their `CommonUtils.Net` canonical form.

## Layout and verification

| Path | Purpose |
|---|---|
| `cmd/protoc-gen-lean-protovalidate/`, `cmd/cel2lean/` | Lean entry points |
| `lean/Protovalidate/Codegen/` | Descriptors, CEL, validation and service generation, proof elaborators |
| `lean/Protovalidate/Validator.lean` | Shared validator API and generated proof commands |
| `lean/Protovalidate/{Cel,Schema}/` | Runtime semantics, compiler and certificate laws |
| `cmd/sourcecert/` | 198 checked CEL certificate fixtures |
| `proto/pb64/authz/v1/`, `generated/` | Authorization protos and canonical Lake sources |
| `examples/{shipping,authz,common}/` | Public API, proofs, services and transitive imports |
| `Conformance/`, `Test/Parity/` | Official runner, registry and [migration baselines](Test/Parity/README.md) |
| `dev/oracle/` | Development-only Go 1.25.5 and CEL-Go v0.29.2 references |

```sh
python3 -I Test/Parity/check.py
bazel test --nocache_test_results //...
integration/downstream/test.sh
lake build
lake build SourceCertificates
Test/lake_smoke.sh  # also requires protoc on PATH
```

The full development suite uses the official upstream Go runner and a
small differential oracle. The root Go SDK and module extensions are
development dependencies. The upstream Bzlmod graph includes Go metadata
for its own tools. The downstream check builds a fresh consumer with a
separate output base and inspects its action graph and fetched repositories
for Go tools.

## Unsupported scope and limits

- The executable official-conformance claim covers
  `standard_rules/bool`. The complete corpus is freshness-classified, and
  each case outside the supported slice has a generator or runtime blocker
  recorded in `Conformance/corpus_registry.tsv`.
- Predefined user-extension rules, the `(?i)` and `\b` regex constructs, and
  evaluation-time-dependent standard rules such as `timestamp.lt_now`,
  `timestamp.gt_now`, and `within` are unsupported. Only standalone source
  certificates can use free `now`, with an explicit timestamp and a proof
  that it matches the observed clock.
- Free identifiers carry no descriptor type, so their literals are
  unchecked and their 32-bit guards use the operand's Lean domain.
- Standalone batch predicates support map lookups under the key binder in
  `m.map(k, m[k])`, `m.filter(k, m[k] > 0)`, and `m.exists_one(k, m[k] > 0)`.
  A lookup proof must stay in scope. Timestamp and duration accessors such
  as `getSeconds()` remain unsupported.
- No formal relation connects `Protovalidate.Cel.Regex` to RE2 beyond the
  differential tests (see
  [regex assurance](#regex-assurance)). No
  formal relation connects `Cel.Format`'s grammars to their RFCs beyond the
  conformance battery and the IPv4/hostname/port recognizer laws (see
  [format assurance](#format-assurance)).
  Both corpora are vendored snapshots of upstream references; the URI, email,
  and IPv6 grammars have no corresponding recognizer laws.
