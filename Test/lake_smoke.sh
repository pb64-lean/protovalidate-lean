#!/usr/bin/env bash
# Run after a standalone lake build. Only protoc is needed for the plugin smoke test.
set -euo pipefail
cd "$(dirname "$0")/.."
bin=$PWD/.lake/build/bin
Test/cel_cli_test.sh "$bin/cel2lean"
lake exe lakeAuthz

out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT

# Exercise shared fallible conditions near CEL's nesting limit.
expr='10 / this > 0'
for ((i = 0; i < 247; i++)); do expr="($expr ? true : false)"; done
printf 'deep\tInt64\tdom=int64\t%s\n' "$expr" | "$bin/cel2lean" -batch - > "$out/Deep.lean"
lake env lean "$out/Deep.lean"

# A batch hint must leave presence to the generated protobuf accessor.
printf 'hasId\tpb64.authz.v1.Principal\tfield=id:uint64\thas(this.id)\n' |
  "$bin/cel2lean" -batch - -import Pb64Authz.principal > "$out/Presence.lean"
cat >> "$out/Presence.lean" <<'LEAN'
#guard !decide (CelCorpus.hasId {})
#guard decide (CelCorpus.hasId {id := 1})
LEAN
lake env lean "$out/Presence.lean"

# Batch predicates can share a name with constructors used by later rows.
"$bin/cel2lean" -batch Test/batch_names.tsv -namespace Demo.Presence > "$out/Names.lean"
cat >> "$out/Names.lean" <<'LEAN'
#guard decide (Demo.Presence.some 1)
#guard decide (Demo.Presence.none 0)
#guard decide (Demo.Presence.inferInstance 1)
#guard decide (Demo.Presence.next 4)
#guard decide (Demo.Presence.miss none)
#guard !decide (Demo.Presence.miss (some (.ofList [(some "x", true)])))
LEAN
lake env lean "$out/Names.lean"

protoc --plugin="protoc-gen-lean-protovalidate=$bin/protoc-gen-lean-protovalidate" \
  --lean-protovalidate_out="lean4_prefix=LocationValid,base_prefix=LocationLean:$out" \
  examples/common/location.proto
grep -Fx 'public import LocationLean.location' "$out/location.lean"
grep -F 'common.v1.Valid.Location.schemaValue' "$out/location.lean"
