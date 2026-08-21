# Generated Go authorization descriptors

These files are checked in intentionally. The `leanvalidate` Go package reads
the custom method option during code generation, so a source checkout must be
usable by `go test ./...`, `go list`, and `gopls` before Bazel has generated
anything.

Regenerate after changing either proto with:

```sh
bazel run //tools:regenerate_authz_go
```

The script uses the repository's Bazel-pinned `protoc` and `protoc-gen-go`, so
the version headers and descriptors are reproducible. The checked-in
`go_library` is also the only Bazel Go implementation of this import path;
Bazel does not compile a second generated copy of these types.
