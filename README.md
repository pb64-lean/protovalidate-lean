# protovalidate-lean

[![CI](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/ci.yml) [![Assurance](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/assurance.yml/badge.svg?branch=main)](https://github.com/pb64-lean/protovalidate-lean/actions/workflows/assurance.yml)

Partial [protovalidate](https://github.com/bufbuild/protovalidate) support for
pure Lean 4, focused on CEL annotation support, consuming and extending
`rules_lean` and `grpc-lean`.

Bazel fetches public GitHub archives for `rules_lean`, `grpc-lean` (including
its protobuf runtime and binary codec modules), `http2-lean`, and `tls13-lean`.
`MODULE.bazel` pins each archive to a commit and verifies it with SHA-256
integrity. Lake pins its dependencies by commit using public GitHub URLs.

| Repository | Pinned commit | GitHub archive integrity |
| --- | --- | --- |
| `rules_lean` | `1113dfd84f3931edfe359710dc3bd3f4749d6307` | `sha256-QtyGzj4As3n0g/tis/RC1UeEKh9fmNVnYxISRIls9+E=` |
| `grpc-lean` | `8c036ce1b21e05ef8c5beb115e083e2d1e72a790` | `sha256-U0WEnVQIhfErpsAdKHrO6lb+siKXIy+pOSckmNQfVd0=` |
| `http2-lean` | `c8d79e622a55e3fdcb30cdd6bff5a264872befb5` | `sha256-KgvEsLDGGIEOum+JQZG9wyAXjka1IuLgeKoEY5yRwQc=` |
| `tls13-lean` | `a7077f0071de8abedc724d968f60d0c770a4b227` | `sha256-g7EMNbspnznr77/k3XJrqVmmg6bvSht25ezMvBUwCZs=` |

Bazel uses the Lean 4.35.0 toolchain from `@rules_lean//nix:toolchain.nix`.
The checked-in `lean-toolchain` names the same release for Lake and editors.

Rather than a procedural CEL evaluator, each CEL-annotated field gets a **Lean
subtype**: a refinement of the plain field type by the proposition the CEL
expression denotes. The proto rule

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

```starlark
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

`lean_protovalidate_library` runs `protoc-gen-lean-protovalidate` (a Go protoc
plugin using `celtolean` as a library) and compiles its output against the
base types. For every message with protovalidate rules it emits, in a parallel
`<package>.Valid` namespace:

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

The Go descriptors for the shared Principal and method option are checked in
under `gen/pb64/authz/v1`. This keeps `go test ./...` and editor tooling usable
without a prior Bazel build. After changing the schemas, regenerate them with
`bazel run //tools:regenerate_authz_go`; the script uses the pinned Bazel
protobuf toolchain. Bazel consumes that checked-in package rather than
compiling a duplicate generated package with the same import path.

For Lake or a Lean-aware editor, materialize the generated authorization
schema sources before building or starting the language server:

```sh
bazel build --output_groups=lean_srcs \
  //proto/pb64/authz/v1:annotations_lean_gen \
  //proto/pb64/authz/v1:principal_lean_gen \
  //proto/pb64/authz/v1:principal_valid_gen
lake build
```

Lake builds `Pb64AuthzGenerated`, `Pb64AuthzValidGenerated`, `Protovalidate`,
and `ProtovalidateSemantics` in its own IDE build tree. Re-run the Bazel command after
changing the authorization schemas or validation rules.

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

The scheme: `M.checkPred b : Protovalidate.Decision (M.ValidPred b)` decides
the whole predicate at once — each step either extends the proof or refutes
it while reporting the first violation in protovalidate rule order — and
`validate` is its `Except` view, so the theorems are instances of the generic
`Decision` lemmas with no per-message proof search. Soundness hands back the
conjuncts over the *input* base value (`(M.validate_sound h).items_elems`),
which downstream code can project and rewrite along without re-running any
checks. `Test/PredSchemeTest.lean` keeps a hand-written mirror of the emission
scheme compiling.

Exact-policy `lean_assurance_test` targets audit axiom closures at
compile time (no `sorryAx`, standard axioms only), covering both the instances
and the scheme they instantiate.  Each target also pins the definitional type
of every principal theorem and the complete in-scope inventory of unsafe,
partial, opaque, `@[implemented_by]`, `@[extern]`, and native dependencies.
Additions *and removals* fail. Every generated example in the repo is audited:

| target | principal theorems |
|---|---|
| `//lean:runtime_assurance` | the generic `Decision` lemmas (`pred_of_toExcept_ok`, `toExcept_isOk`, `decodeThenValidate_sound`), the presence plumbing, `size_mapArray` — plus a scan of the whole `Protovalidate.Cel`/`Runtime` surface the generated propositions are stated over |
| `//lean:format_laws_assurance` | the `Cel.Format` recognizer laws (see [format assurance](#format-assurance-what-the-battery-does-and-does-not-say)), headed by `ipv4Value?_lt` |
| `//examples/authz:authorized_service_assurance` | soundness and completeness of the generated policies for `ExampleService` and `SelectionService` |
| `//examples/shipping:shipping_valid_assurance` | `shipping.v1.Valid.{Order,Item}` source preservation, validator soundness/completeness, decode, and the validated `Order.payer_Type` sum |
| `//examples/shipping:inventory_valid_assurance` | source preservation across scalar, optional, oneof, nested, repeated, and map examples; `Product`/`Payment` validator and decode laws |
| `//examples/common:money_valid_assurance` | `common.v1.Valid.Money` — the cross-target embed, audited at its source |

A repeated-message field's own rules are stated over the *validated* array
(`Protovalidate.mapArray b.f Elem.ofPred h.f_elems`), because those rules may
mention the element type's refinements. `Protovalidate.size_mapArray` moves
the structural ones back to `b.f` (`(mapArray …).size = xs.size`); it is a
propositional rewrite, not a definitional one, which is why the conjunct is
not phrased over `b.f` directly. `toBase` is likewise not a left inverse of
`ofPred` — it drops the base value's unknown wire fields — so message rules
traversing a validated field cannot be restated over the base value at all
(`Test/PredSchemeTest.lean` witnesses both facts).

### Standard rules

The standard rule vocabulary lowers onto the same refinement machinery
(mostly by synthesizing the equivalent CEL; enum and element rules assemble
Lean directly):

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
Generation rejects populated predefined rule extensions and unknown rule
fields anywhere in an annotation, including nested item, key and value rules.

`string.pattern` regexes are gated at codegen time against the runtime
engine's own grammar (a Go port, plus RE2 validity), then `#guard`-checked at
Lean compile time — both for acceptance and against a per-pattern battery of
RE2-labelled probe strings (see
[regex assurance](#regex-assurance-what-the-guards-do-and-do-not-say)) — and
decided at runtime by the pure-Lean engine in
`Protovalidate.Cel.Regex` (a Pike-VM NFA: classes, Perl classes, anchors,
alternation and bounded quantifiers).

An explicitly present empty string that fails a format check gets the
corresponding Buf violation ID, such as `string.email_empty` or
`string.uri_empty`. This also applies to the first failing repeated item,
map key or map value. The empty URI reference is valid.

The `email/hostname/ip/uri/...` formats are real implementations in
`Protovalidate.Cel.Format` following protovalidate's grammars, differentially
tested at Lean compile time against protovalidate's own conformance suite (see
[format assurance](#format-assurance-what-the-battery-does-and-does-not-say)).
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
    (if h : x.size < 9223372036854775808 then x.size > 0 else False) }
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
(if h : x.size < 9223372036854775808 then x.size ≤ 100 else False) ∧ ¬Cel.contains x "bad"

$ bazel run //cmd/cel2lean -- -var s -json 'this == "" || this.isEmail()'
{"source":{"original":"this == \"\" || this.isEmail()","expr":"(.call \"_||_\" none [(.call \"_==_\" none [(.ident \"this\"), (.literal (.string \"\"))]), (.call \"isEmail\" (some (.ident \"this\")) [])])","depth":3},"lean":"s = \"\" ∨ s.isEmail","var":"s","kind":"prop","prec":30}
```

It is written in Go around the **official cel-go parser** (with macro
expansion disabled, so `all`/`exists` arrive as calls and can be rendered as
binders). That choice anchors the hardest part — CEL grammar, escapes,
precedence, macro shapes — on the reference implementation; the translator
itself is a compact syntax-directed mapping (`celtolean/`). Go is a
codegen-time dependency only: nothing generated depends on Go at runtime. The
protoc plugin reads the `buf.validate` descriptor extensions through Go's
first-class protobuf library support.

### Standalone and descriptor-aware translation

The standalone CLI takes a CEL expression and an optional binder name. Its
output relies on Lean to elaborate expressions against the types in scope.
The protoc plugin also supplies descriptor-derived field and presence views
and scalar types. It recognizes bare Boolean predicates such as `this.enabled`
and `!this.disabled`, checks numeric widths, projects enum numbers, and
resolves map keys during generation.

- Integer literals can stay polymorphic (`this >= 1` → `x ≥ 1`).
- CEL functions map to dot notation resolved by the receiver's type
  (`size()` → `.size`, `startsWith` → `.startsWith`).
- Lean reports type errors for expressions that reach elaboration with
  unresolved names or incompatible operand types.
- Unary `!` requires a known Boolean. Unary `-` requires a signed integer or
  floating-point value. In batch mode, `field=enabled:bool` supplies the
  type for `!this.enabled` when no protobuf descriptor is available.

The code generator wraps the translated proposition in `{ x : T // … }`.

### Mapping

| CEL | Lean | note |
|---|---|---|
| `&&` `\|\|` `!` | `∧` `∨` `¬` | Props; `&&`/`\|\|` chains flattened |
| `==` `!=` | `=` `≠` | Total propositional operands use `↔` or its negation. Floating operands use `Cel.floatEq` or its negation. Timestamps and durations use `BEq` on total nanoseconds, ignoring unknown fields. |
| `<` `<=` `>` `>=` | `<` `≤` `>` `≥` | `Cel.floatOrderOk` guards ordered double comparisons against NaN |
| Enum comparisons | `e.toInt32 = n`, `e.toInt32 < n`, … | Descriptor-typed enum operands use their protobuf numbers |
| `e in c` | `Cel.containsBy (fun a b => a == b) e (Cel.toList c)` | `Cel.toList` supplies sequence elements or map keys. The comparator adapts to known numeric and enum types. |
| `+ - * / %` | `+ - * / %` | `+` on strings/bytes/lists via `Add` shims; int/uint ops carry `Cel.addOk`-style overflow guards (see below) |
| `c ? p : true` | `c → p` | For total operands, `c ? p : false` also becomes `c ∧ p` and `c ? true : p` becomes `c ∨ p`. |
| `c ? a : b` | `if c then a else b` | Only the selected branch contributes errors. Translation rejects unresolved or incompatible branch types, including nested collection elements and map keys, even through `dyn`. |
| `'lit'`, `b'lit'`, `123`, `1.5`, `null` | `"lit"`, `ByteArray.mk #[0x6c, 0x69, 0x74]`, `123`, `Float.ofBits 0x3ff8000000000000`, `none` | A null test checks the selected branch and retains its lookup guards. An unset protobuf message field yields its default instance. Use `has(this.child)` to test presence. |
| `[1, 2]` / `{'k': v}` | `#[1, 2]` / `Std.HashMap.ofList [("k", v)]` | repeated fields are `Array` |
| `this` / `this.f` / `l[i]` | binder / `x.f` / guarded `(l[i]?).get h` | binder auto-renamed on collision; indexing guarded by `isSome` (CEL errors out of range) |
| `size(e)`, `e.size()` | `e.size` | Guarded by `e.size < 9223372036854775808`. String size counts Unicode code points. |
| `contains` | `Cel.contains e a` | typeclass: substring vs element vs subslice |
| `startsWith` `endsWith` | `.startsWith` `.endsWith` | + `ByteArray` shims |
| `matches` | `Cel.regexMatch e r` | pure-Lean RE2-subset engine (`Cel.Regex`); literal patterns gated at generation time + `#guard`ed at Lean compile time |
| `has(e.f)` | `e.has_f` or a descriptor-derived presence check | Explicit presence uses `.isSome`. Map-key presence checks `(m["key"]?).isSome`. |
| `l.all(v, p)` / `l.exists(v, p)` | `∀ v ∈ l, p` / `∃ v ∈ l, p` | |
| `l.exists_one(v, p)` | `l.countP (fun v => decide p) = 1` | Counts each matching element, including duplicates. `decide` converts a `Prop` to `Bool`. |
| `l.map(v, e)` / `l.filter(v, p)` | `l.map (fun v => e)` / `l.filter (fun v => decide p)` | Three-argument `map` filters before mapping |
| `l.unique()` | `Cel.uniqueBy (fun a b => a == b) (Cel.toList l)` | Decidable pairwise distinctness. Known enum and `float` elements compare through `.toInt32` and `.toFloat`. |
| `isNan` `isInf` | `.isNaN` `.isInf`/`.isInfSign` | |
| `isEmail` `isHostname` `isUri` `isUriRef` `isIp` `isIpPrefix` `isHostAndPort` | `.isEmail` ... | real grammars in `Cel.Format` (HTML-standard email, RFC 1034, RFC 4291 + RFC 4007 zones, RFC 3986 + RFC 6874, CIDR) |
| `int() uint() double() bool()` | `Cel.toInt` / `Cel.toUInt` / `Cel.toDouble` / `Cel.toBool` | Partial conversions add definedness guards. String literals passed to `double` fold to binary64 bits or a failing guard. |
| `string(e)` / `bytes(e)` / `dyn(e)` | `Cel.toString e` / `e.toUTF8` / `e` | `Cel.toStringOk e` guards string conversion, including UTF-8 validation for bytes |
| `timestamp(e)` / `duration(e)` | `Cel.Timestamp.mk s n` / `Cel.Duration.mk s n` for literals | Runtime parsing uses `Cel.timestamp` / `Cel.duration` with definedness guards |
| Free `now` | Code generation error | Validators have no evaluation timestamp |

Emitted propositions are **`Decidable`** end to end (asserted by the test
corpus), so runtime validation can construct subtype values by deciding the
refinement after decoding.

### Semantic notes

An erroring CEL rule is **not satisfied**. Generated predicates enforce the
definedness checks listed below. Boolean composition retains separate true
and false predicates so errors can be absorbed by a deciding operand without
becoming false values under negation. Source certificates relate emitted
predicates to evaluation of the original CEL syntax. List and map literals
require defined elements, keys and values. A `map` comprehension requires a
defined result for every selected element, even if only the size is read.

- **Null comparisons** translate the whole operand before simplifying the
  result. A fallible operand must produce a value, even if that value is
  always non-null. Boolean ordering and equality require both operands to
  evaluate successfully. A literal `null` arm is allowed in a conditional
  tested directly for null.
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
  conditionals evaluate only the selected branch. Index proofs inside
  `exists_one`/`map`/`filter` bodies
  produce source-located generation errors.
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
  or in the JSON `warnings` field.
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

`celtolean.Certify` emits a kernel-checked equivalence between the generated
predicate and `Cel.Source.accepts (Cel.Source.eval native depth environment ast)`.
The syntax tree contains the original operators, literals, selections, and
comprehensions. The evaluator distinguishes a successful false result from
an evaluation error.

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

The list proofs project arrays to lists recursively, including both sides of
membership tests. They cover nested strings, booleans, bytes, and numbers,
including comparisons between signed and unsigned elements. Map construction carries
an entry-permutation witness. Lookup, membership, size, and quantified
predicates use proved order-independent observations.
Ordered map-to-sequence transformations are outside this fragment.
Authorization predicates can test a conditional message against `null`.
Source certificates reject conditionals that mix a null literal and a
non-null branch because they require a single reflected value type.
Whole-map and message equality, sequence concatenation, and timestamp or
duration arithmetic and formatting also lack compiler bridges. A missing
bridge fails generation or Lean certificate elaboration; it does not produce
a preservation theorem.

CEL parsing, descriptor ingestion, and serialization of the original syntax
remain input boundaries. Native IEEE operations, recognizers, parsing,
formatting, clock access, descriptor default lookup, and native enum-default
numeric observations have named scalar or descriptor contracts in the theorem
parameters. No contract asserts agreement
for an entire rule. Proof modules are imported at the meta stage by generated
runtime modules.

`Cel.Source.Compiler.floating_nonvacuous` constructs a joint witness for
the floating-point contracts without hypotheses. The kernel checks that
Lean's binary64 model satisfies the exact-ratio comparisons and guarded
integer conversions. `Cel.Source.Compiler.floating_contracts` also lets a
caller install this interpretation while retaining its other native operations.

Standard timestamp and duration bounds compare total nanoseconds. Their
schema correspondence applies to the native observations in the theorem;
it does not supply a global well-formedness assumption for WKT values.

`//cmd/sourcecert:certificates_assurance` checks arbitrary-input certificates
and audits their dependencies and selected exact statements. These include
signed subtraction, conditional literals wider than 32 bits, and error
propagation in list and map literals and `map` comprehensions. Compiled
differential cases in `//Test:semantic_corpus_test` separately exercise the
emitted runtime predicates against CEL-Go.

### Checked schema fragment

For arbitrary base messages, generated `M.schema_preserves` proves
`M.ValidPred b ↔ M.schemaRules.Accepts native (M.schemaValue b)`.
`schemaRules` retains the original field descriptors, standard annotations,
and CEL syntax. Its serializer reads those inputs independently of predicate
lowering. Descriptor ingestion and direct annotation serialization remain
input boundaries; the theorem checks the resulting observation.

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
  an individual member is ignored with a note (the active case already
  implies presence). Unconstrained oneofs use the base sum.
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
  Bazel passes the declaring module's schema proof parameters to consumers,
  including those that also import a validated variant of that base type.
  An imported child that requires validation must have a `valid_deps` entry.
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
  [regex assurance](#regex-assurance-what-the-guards-do-and-do-not-say) for
  the layers that prevent it and their exact scope. `validate` reports the
  first violation (fieldPath, ruleId, message); `toBase` drops unknown
  fields.
- A field's rules are decided as one dependent-`if` chain drawing hypothesis
  names from a fixed 64-name pool; a field carrying more than 64 rules is a
  generation-time error rather than Lean with a captured binder.

### Regex assurance: what the guards do and do not say

`string.pattern` and CEL `matches` are decided at runtime by
`Protovalidate.Cel.Regex`, a pure-Lean Pike VM. It is *trusted code*: no
theorem relates it to a mathematical semantics of regular expressions. What
protects it is a generation-time gate plus two compile-time batteries, and it
is worth being exact about their reach.

**Enforced.** For every *literal* pattern:

1. `celtolean.RegexAccepted` (a hand-written Go port of the Lean engine's
   grammar) must accept it, and Go's RE2 (`regexp.Compile`) must accept it —
   a source-located generation error otherwise. Both subset parsers exclude
   POSIX named classes, multi-digit octal escapes and `[]-a]`. They treat
   malformed counts such as `x{02}` as literal text. Go 1.25.5 can factor
   `A` and `[Aa]` together and lose the distinction between their case
   rules. Both parsers reject alternatives that could mix those literals,
   including after a common prefix or inside a fixed repeat. This check
   conservatively treats two-character classes containing non-ASCII
   characters as possible case pairs. The subset allows repetition bounds
   up to 512. Both engines limit the nested count product and
   syntax-tree height to 1000. Captures add one level, while grouping
   with `(?:…)` is transparent. Near the height limit both subset parsers
   reserve room for prefix factoring after Go merges character classes
   and flattens alternatives. They can reject a pattern that Go optimizes
   to a shallower tree. Both subset parsers bound Go 1.25.5's cumulative
   rune charges at 33,554,432. Pushing a literal or character class again
   when closing a group counts its rune slice again. Repetition counts
   do not multiply this charge. Both parsers also apply Go's
   3,355,443-instruction limit before prefix factoring and class merging.
   They count repeated copies and optional branches, and check each
   subexpression even if an enclosing `{0}` discards it. They reserve
   space for sizes Go can retain when reusing nodes during prefix
   factoring and literal rewrites. These conservative checks can reject
   patterns that Go accepts.
2. Each generated `#guard` binds the pattern once and checks
   `Cel.Regex.accepts`. This prevents a parser failure from turning
   `!this.matches(p)` into an unconditional success.
3. The same guard compares `Cel.regexMatch` with Go's `regexp.MatchString`
   on up to 16 probes. The generator walks the pattern's RE2 syntax tree,
   combines compatible branches across anchors, samples repetition counts
   and character classes, then adds perturbations as space permits. The
   walk samples both forms of folded literals and skips classes containing
   only Unicode surrogates. Every probe, including the first matching
   witness, is limited to 96 UTF-8 bytes. The entire battery has a budget
   of 4,194,304 estimated program instructions times input positions,
   counting the initial position of each probe. For some patterns only
   negative probes fit.
   The `Test/cel_corpus.tsv` rows use the same guards.

`//Test:semantic_corpus_test` also compares Lean compilation and matching
directly with Go's `regexp.Compile` and the resulting matchers. It includes
rejected expressions, such as 1000 nested captures, that cannot pass through
the generator's literal gate.

**Scope of the checks**

- Agreement on a finite sample cannot establish language equivalence.
  Go's engine is outside the formal model. The guards run at elaboration
  time and do not enter the axiom closure of `validate_sound`.
- The generator rejects dynamic patterns such as `this.matches(this.other)`.
  Hand-written callers with an untrusted pattern should use
  `Cel.regexMatchChecked` to distinguish parser failure from a failed match.
- `Recognizers.compileRegex` assumes the backend successfully compiles each
  admitted pattern and agrees on every input. A native compilation failure
  produces a CEL error, including under negation.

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

### Format assurance: what the battery does and does not say

`Protovalidate.Cel.Format` implements protovalidate's well-known string
formats (`email, hostname, address, ip, ipv4, ipv6, ip_prefix,
ip_with_prefixlen, host_and_port, uri, uri_ref`) as hand-written grammars.
Like the regex engine it is *trusted code*: no theorem relates it to the RFCs.

**Enforced.** `//Test:format_corpus_test` compiles `Test/format_corpus.tsv`
into a module of `#guard`s and Lean re-decides every one at elaboration time.
The corpus is **upstream protovalidate's own conformance suite** — the
`cases_is_*.go` / `cases_strings.go` expectations in the `protovalidate` bazel
module this build already depends on, which are normative for every
protovalidate runtime — extracted by `cmd/formatcorpus -extract` (a dev-time
step; the build only reads the TSV). 731 labelled inputs, covering the RFC
edge cases the suite exercises: trailing dots, all-digit labels, 63/64-char
labels, IPv6 zone identifiers, bracketed and zone-bearing hosts, IPvFuture,
percent-encoded UTF-8 in hosts, port ranges, leading zeros, uppercase hex,
IDN labels, empty parts. Each row is checked through the expression *codegen
emits* (`x.isIpPrefix 4 true`, the `isHostname || isIp` disjunction
`string.address` lowers to, the `Cel.regexMatch` calls `string.uuid` /
`string.tuuid` lower to), so a wrapper-level slip is caught too.

**Not enforced — do not read more into the battery than this.**

- It is **differential testing against a finite corpus**, not a proof that
  `Cel.Format` implements the RFCs, and not a proof that it agrees with
  protovalidate on inputs the corpus does not contain. There is no equivalence
  theorem and none is claimed.
- `#guard` is kernel evaluation of a closed `Bool`, not a proof carried in any
  theorem's axiom closure — a generated `validate_sound` does not depend on it.
- The corpus is a **vendored snapshot** of one `-extract` run; the build does
  not detect additions to the upstream corpus.
- Formats protovalidate has that this repo does not lower at all (`ulid`,
  `well_known_regex`) are rejected at generation time, so they have no
  corpus rows.

**Proved, not sampled.** `Cel.Format`'s recognizer laws
(`lean/Protovalidate/Cel/FormatLaws.lean`, audited by
`//lean:format_laws_assurance`) carry the complementary kind of evidence —
properties holding for *every* input rather than for corpus points. The
load-bearing one is `ipv4Value?_lt`: the value an accepted IPv4 address denotes
really is below `2 ^ 32`, which is exactly what `isIpPrefix`'s host-bit masking
(`v % 2 ^ (32 - len)`) assumes. The others pin documented shape claims
(`ipv4Value?_length`, `isHostname_length`, `isPort_le`, `isIp_version` — only
versions 0/4/6 are ever accepted). The URI, email and IPv6 grammars have no
corresponding recognizer laws; their evidence is the corpus alone.

## Layout

```
celtolean/            Go library: CEL AST → Lean expression (golden tests)
cmd/cel2lean/         CLI: single expression, -json, -batch corpus→Lean
cmd/protoc-gen-lean-protovalidate/  protoc plugin entry point
leanvalidate/         plugin codegen: descriptors + buf.validate rules → Lean
lean/Protovalidate/   Lean runtime (modules Protovalidate.Cel, .Runtime) plus
                      Cel/FormatLaws.lean (recognizer theorems, not runtime)
protovalidate/        Starlark API: lean_protovalidate_library (defs.bzl)
Test/                 corpus TSV + genrule compiling every translation with
                      Decidable assertions (build_test) + stand-in msg types.
                      The driver infers numeric domains from Lean scalars,
                      arrays, lists, and maps. Use `dom=<proto kind>` to
                      specify a domain explicitly.
                      format_corpus.tsv holds protovalidate's conformance
                      expectations for the string formats (see format
                      assurance above).
Conformance/          pinned official v1.2.2 supported-slice executor, corpus
                      classification, expected-failure and freshness gates
cmd/formatcorpus/     extracts that corpus from an upstream protovalidate
                      checkout, and renders it as the Lean #guard battery
examples/shipping/    end-to-end pipeline example + runtime lean_test
```

(Lean sources sit under `lean/` — with the prefix stripped from module names —
because `Protovalidate/` would collide with the `protovalidate/` Starlark
package on case-insensitive filesystems.)

```
bazel test //...     # Go golden tests, corpus compile test, e2e runtime test
```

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
- CEL translation rejects index proofs inside `exists_one`/`map`/`filter`
  bodies and timestamp and duration accessors such as `getSeconds()`.
- No formal relation connects `Protovalidate.Cel.Regex` to RE2 beyond the
  per-pattern differential batteries (see
  [regex assurance](#regex-assurance-what-the-guards-do-and-do-not-say)). No
  formal relation connects `Cel.Format`'s grammars to their RFCs beyond the
  conformance battery and the IPv4/hostname/port recognizer laws (see
  [format assurance](#format-assurance-what-the-battery-does-and-does-not-say)).
  Both corpora are vendored snapshots of upstream references; the URI, email,
  and IPv6 grammars have no corresponding recognizer laws.
