# Generator parity

The reference tree is `809fd3bd6d53c8ebee2f557f20dc476578f4bbcf`, with Go
1.25.5, CEL-Go v0.29.2, Protovalidate v1.2.2 and Lean 4.35.0. Captures were
taken from that tree in a separate working directory. Keep these inputs
independent of the Lean implementation under test. Review any change against
the original oracle and its dependency pins.

Run from the repository root.

```sh
python3 -I Test/Parity/check.py
bazel test //... --nocache_test_results --test_output=errors
lake build
lake build SourceCertificates
Test/lake_smoke.sh
integration/downstream/test.sh
```

`tests.tsv` maps all 114 Go tests to Bazel gates. The replay count records
direct calls captured in `types.jsonl` and `requests.jsonl`. Zero denotes
a separate check, such as a limit test or an elaborated certificate.
The list of original (file, test) pairs is pinned by digest and was checked
against a passing Go test run. The 25 cases that require emission or
diagnostic checks now exercise the real plugin, compiled edge cases in
`Test/edges.proto`, or the shipping example.

## What each gate compares

- `cel_frontend_test` replays 1,049 parser outcomes including exact original
  trees and depth on success, 662 translation outcomes including result kind,
  104 regex admission cases and 48 Go probe sets. It checks 511 admitted
  input labels and requires rejection of the mixed-folding pattern with
  the remaining 15 labels. Additional cases exercise the resource limits.
- `cel_corpus_test` compiles 2,649 corpus expressions against Lean types
  and a separate batch with five names that exercise declaration hygiene.
  The shipping test separately compiles 24 batch predicates against the
  generated `Order` type to check oneof presence, optional scalar defaults
  and map validation with unknown wire fields.
  It also checks all 100 standalone `TestTranslate` propositions for
  definitional equality with the original Go output. The last pair on
  those rows in `types.jsonl` gives the test type and reference term.
  `runtime_test` exercises parameterized types, nested field hints, map
  keys and values, arithmetic across 32-bit boundaries, widened sequence
  comparisons after filtering, method overloads, IEEE equality inside nested
  collections, empty maps with all six key types, empty literals under null
  tests, and reserved names with positive and negative inputs. Sparse field
  tests also cover overload errors under negation and null tests, timestamp
  and duration identities, exact map lookups versus sequence comparisons
  around 2^53, cross-collection indexing, and linked iterator types in
  arithmetic, nested literals and conditional branches. Additional cases
  cover dynamic comprehension receivers, empty-list concatenation, Boolean
  operands, the UTC representation of protobuf timestamps, map construction
  with unhinted and dynamic keys, mixed scalar literals, structural row
  equality, independently dispatched arithmetic, enum sequences and field
  reads on products and scalar keys in both clause orders. Mixed-key tests
  check exact integer identity, replacement, lookup and equality in both
  directions. They distinguish invalid stored keys from absent optional
  maps through comparison, packing, indexing, conditional evaluation,
  uniqueness of products, sums and nested records, and membership in empty
  sequences. Map iteration and scalar equality cover invalid signed and
  unsigned tags, byte-string keys, explicit `dyn` comparisons in both
  directions, negation and CEL error masking. Wire metadata tests preserve
  protobuf time values and exercise checks on adjacent user maps.
  Empty maps and optional keys exercise membership, indexing, equality
  and uniqueness, including a valid hit alongside an invalid stored key.
  Presence tests cover optional and projected maps with and without field
  hints, malformed keys under negation, and collisions between field names
  and protobuf accessors.
  Tagged scalar tests cover conversions, nested optional nulls
  and subsequent collection operations. Unhinted fields exercise arithmetic
  widening and dynamic probes against literal and typed maps. Other cases
  compare nested optional values and IEEE numbers inside products, widen
  optional arithmetic operands, iterate over optional collections, and
  select fields through optional maps and records, including aliased types.
  Null checks cover hinted optional fields through collection literals,
  indexing, comprehensions and map key checks. Hinted arithmetic and
  string methods exercise absent values, default getters, overflow,
  negation and error absorption. Other cases exercise optional arrays
  and elements through nested comprehensions, checked Boolean conditions,
  sparse conditional arms in lists and maps, concatenation in both orders,
  nullable enum elements after indexing and filtering, whole-collection
  searches and map literals with mixed key storage. Nested tests follow
  tagged values through conditionals, lookups, and all five comprehensions,
  and combine nullable enums with integer collections in both orders.
  They also compare mixed and homogeneous siblings and check that
  enum aliases with the same protobuf number count as duplicates.
  Both `in` and `contains` search nullable records without requiring a
  comparator on the payload. Duration conversions cover both signed
  nanosecond limits and saturation beyond each limit, including through
  dynamic and tagged values.
  The [batch notes](../../README.md#standalone-and-descriptor-aware-translation)
  describe where CEL-Go differs on map literals and presence tests on lists.
- `lean_semantics_test` checks the 313 CEL-Go results from the semantic
  corpus (168 true, 48 false, 97 errors) and 388 separate regression cases.
  `semantic_corpus_test` runs the development oracle against the same
  outcomes. It compares Go regex compilation and matching, shortest decimal
  printing for 2,655 binary64 and 1,369 binary32 inputs, and conversion
  of 527 integer magnitudes.
- `descriptor_test` replays 43 requests from Go tests, reattaching the
  extension registry that the tests supplied separately. It also reads
  the real transitive descriptor sets, including 181 built-in predefined
  annotations. Unknown fields and populated user rule extensions must
  still fail. `schemas.tsv` fingerprints the original rule trees, including
  CEL and ignored fields, for all 55 example and principal messages.
- `plugin_test` sends binary requests to the Lean executable for authorization
  errors, field limits, predefined annotations and oneof notes. `generated_test`
  compiles and runs the corresponding validators and policy proofs. Cases
  include shadowed comprehension variables, heterogeneous map equality,
  the 64-check boundary for repeated messages, nested quantifiers, schema
  and oneof name collisions, nested filters and nullable conditionals,
  conditional message receivers with escaped protobuf names, and messages
  named after scalar aliases or containing fields named after enum helpers.
  The collision fixture gives an optional enum and a oneof arm the same
  constructor name and checks both presence and value selection.
  The imported proto2 fixture checks required field presence after list
  indexing, quantification and map lookup, including absent nested parents.
- `legacy-surface.tsv` records the previous 1,509 public declarations.
  Transparent enum reduction eliminated seven default hypotheses.
  All 1,502 remaining types were compared for definitional equality with
  the reference generator under the new pins. `validator_surface_test`
  fingerprints that API in 12 generated modules and also checks the 55
  schema fingerprints against elaborated Lean declarations. It also
  checks all 179 diagnostic occurrences in the examples and conformance
  modules by declaration, field path, rule ID and message.
- `assurance.tsv` records the principal type maps, trust limits and audit
  scopes of the 18 original exact policies. The gate requires the added
  `CommonUtils` exclusion for each affected policy and checks the original
  limits against the snapshot. The full suite runs 23 exact
  policies with 423 principal statement entries. The generated witness
  policy covers all 75 concrete `schema_verified` theorems, including
  `Route` with both owners' observations of `Location`.
- `certificates.tsv` preserves the 198 source inputs from `cmd/sourcecert`.
  The replacement elaborates them in Lean. The original statements were
  checked by assigning each replacement theorem at its old type.
  `schema_certificate_test` pins the resulting types and their stronger
  three-outcome statements. `certificates_assurance` retains the original
  exact principal statements. The new assurance targets also cover regex
  semantics, compiler contracts, schema composition and a working validator.

The hashes detect drift under the pinned toolchain. Kernel checking and
exact assurance establish the proof obligations. The official runner
continues to exercise the supported Boolean slice, with the complete
36-file classification and an empty expected-failure set.
