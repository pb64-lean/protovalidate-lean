#!/usr/bin/env bash
# Build as a separate Bazel root with its own clean output base.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
mkdir -p .lake
tmp=$(mktemp -d "$root/.lake/consumer.XXXXXXXX")
mkdir "$tmp/work"
cd "$tmp/work"
consumer_bazel() {
  bazel --nohome_rc --noworkspace_rc --output_base="$tmp/output" "$@"
}
cleanup() {
  consumer_bazel shutdown
  cd "$root"
  chmod -R u+w -- "$tmp" 2>/dev/null || true
  rm -rf -- "$tmp"
}
trap cleanup EXIT

cp "$root/.bazelversion" "$root/integration/downstream/"{window.proto,Check.lean} .
cp "$root/integration/downstream/BUILD.bazel.in" BUILD.bazel
# Only a root module can select archive overrides. Reuse the exact archive
# pins and Lean toolchain, without the conformance patches or dev extensions.
{
  echo 'module(name = "consumer")'
  echo 'bazel_dep(name = "protovalidate_lean", version = "0.1.0")'
  echo 'local_path_override(module_name = "protovalidate_lean", path = "../../..")'
  sed -n '/^# Base Lean build rules/,/^# Proto codegen dependencies/p
    /^bazel_dep(name = "protobuf",/p
    /^bazel_dep(name = "protovalidate",/p
    /^lean = use_extension/,$p' "$root/MODULE.bazel" | sed 's/, dev_dependency = True//'
} > MODULE.bazel

flags=(--noshow_progress --color=no --jobs=4)
consumer_bazel test "${flags[@]}" --nocache_test_results --test_output=errors //:direct
consumer_bazel aquery "${flags[@]}" --output=jsonproto 'deps(//:direct)' > graph.json
python3 -I - "$tmp/output/external" <<'PY'
import json
import pathlib
import sys

external = pathlib.Path(sys.argv[1])
graph = json.loads(pathlib.Path("graph.json").read_text())
actions = graph["actions"]
labels = {t["label"] for t in graph["targets"]}
canonical = "//proto/protovalidate/buf/validate:validate_proto"
resolved = [label for label in labels if label.endswith(canonical)]
assert len(resolved) == 1 and resolved[0].split("//")[0].strip("@+") == "protovalidate", resolved
assert any(a["mnemonic"] == "ProtoGenLeanProtovalidate" for a in actions)
assert not any(a["mnemonic"].startswith("Go") for a in actions)
assert not any("go_sdk" in label or "rules_go" in label for label in labels)
# Upstream protovalidate registers toolchains in Bzlmod. Its generated
# registration and nogo alias repos may contain metadata only. An SDK repo,
# its fetch marker, or an actual toolchain binary fails this check.
metadata = {
    "go_toolchains": {"BUILD.bazel", "REPO.bazel"},
    "io_bazel_rules_nogo": {"BUILD.bazel", "REPO.bazel", "scope.bzl"},
}
for repo in external.iterdir():
    if "go_sdk" in repo.name:
        name = repo.name.removesuffix(".marker").split("+go_sdk+")[-1]
        assert name in metadata, repo
        if repo.is_dir():
            assert {f.name for f in repo.iterdir()} == metadata[name], repo
            assert all(f.is_file() for f in repo.iterdir()), repo
    assert not any((repo / exe).exists() for exe in ("bin/go", "go/bin/go", "bin/gofmt")), repo
print(f"{resolved[0]} resolved once, {len(actions)} actions, zero Go actions or SDKs")
PY
