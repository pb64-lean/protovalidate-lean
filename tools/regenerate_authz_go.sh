#!/usr/bin/env bash
set -euo pipefail

repo_root="${BUILD_WORKSPACE_DIRECTORY:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}"
cd "$repo_root"

authz_runfiles_dir="${RUNFILES_DIR:-${0}.runfiles}"
if [[ -d "$authz_runfiles_dir" ]]; then
  protoc="$(find -L "$authz_runfiles_dir" -type f -path '*/protobuf+/protoc' -print -quit)"
  plugin="$(find -L "$authz_runfiles_dir" -type f -path '*/protoc-gen-go_/protoc-gen-go' -print -quit)"
  descriptor_proto="$(find -L "$authz_runfiles_dir" -type f -path '*/google/protobuf/descriptor.proto' -print -quit)"
  duration_proto="$(find -L "$authz_runfiles_dir" -type f -path '*/google/protobuf/duration.proto' -print -quit)"
  field_mask_proto="$(find -L "$authz_runfiles_dir" -type f -path '*/google/protobuf/field_mask.proto' -print -quit)"
  timestamp_proto="$(find -L "$authz_runfiles_dir" -type f -path '*/google/protobuf/timestamp.proto' -print -quit)"
  validate_proto="$(find -L "$authz_runfiles_dir" -type f -path '*/buf/validate/validate.proto' -print -quit)"
  protobuf_includes=(
    "${descriptor_proto%/google/protobuf/descriptor.proto}"
    "${duration_proto%/google/protobuf/duration.proto}"
    "${field_mask_proto%/google/protobuf/field_mask.proto}"
    "${timestamp_proto%/google/protobuf/timestamp.proto}"
  )
  validate_include="${validate_proto%/buf/validate/validate.proto}"
else
  bazel build \
    @protobuf//:protoc \
    @org_golang_google_protobuf//cmd/protoc-gen-go:protoc-gen-go \
    @protovalidate//proto/protovalidate/buf/validate:validate_proto

  execution_root="$(bazel info execution_root)"
  protoc_rel="$(bazel cquery @protobuf//:protoc --output=files 2>/dev/null | tail -n 1)"
  plugin_rel="$(bazel cquery @org_golang_google_protobuf//cmd/protoc-gen-go:protoc-gen-go --output=files 2>/dev/null | tail -n 1)"
  validate_rel="$(bazel cquery @protovalidate//proto/protovalidate/buf/validate:validate_proto --output=files 2>/dev/null | tail -n 1)"

  protoc="$execution_root/$protoc_rel"
  plugin="$execution_root/$plugin_rel"
  protobuf_tail="${protoc_rel#*external/}"
  protobuf_repo="${protobuf_tail%%/*}"
  validate_tail="${validate_rel#*external/}"
  validate_repo="${validate_tail%%/*}"
  protobuf_includes=("$execution_root/external/$protobuf_repo/src")
  validate_include="$execution_root/external/$validate_repo/proto/protovalidate"
fi

protoc_args=(-I proto)
for protobuf_include in "${protobuf_includes[@]}"; do
  protoc_args+=(-I "$protobuf_include")
done

"$protoc" "${protoc_args[@]}" \
  -I "$validate_include" \
  --plugin="protoc-gen-go=$plugin" \
  --go_out=. \
  --go_opt=module=github.com/petersonbill64/protovalidate-lean \
  proto/pb64/authz/v1/principal.proto \
  proto/pb64/authz/v1/annotations.proto
