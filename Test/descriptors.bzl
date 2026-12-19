"""Give the Lean request tests the actual transitive descriptor sets."""

load("@rules_lean_grpc//:proto.bzl", "LeanProtoLibraryGenInfo")

def _descriptors_impl(ctx):
    return [DefaultInfo(files = depset(transitive = [
        p[ProtoInfo].transitive_descriptor_sets
        for p in ctx.attr.protos
    ]))]

descriptors = rule(
    implementation = _descriptors_impl,
    attrs = {"protos": attr.label_list(providers = [ProtoInfo])},
)

# The pinned lean_proto_library macro does not expose the plugin's proto2
# opt-in. Generate the base-only fixture with the same import provider.
def _proto2_fixture_impl(ctx):
    src = ctx.file.src
    prefix = ctx.attr.module_prefix
    out = ctx.actions.declare_file(prefix + "/" + src.basename.removesuffix(".proto") + ".lean")
    plugin = ctx.executable._plugin
    ctx.actions.run(
        executable = ctx.executable._protoc,
        tools = [plugin],
        inputs = [src],
        outputs = [out],
        arguments = [
            "--plugin=protoc-gen-lean4=" + plugin.path,
            "--lean4_out=allow_proto2=true,lean4_prefix=" + prefix + ":" + out.dirname,
            src.path,
        ],
    )
    files = depset([out])
    return [
        DefaultInfo(files = files),
        LeanProtoLibraryGenInfo(lean_srcs = files, module_prefix = prefix, proto_paths = [src.path]),
    ]

proto2_fixture = rule(
    implementation = _proto2_fixture_impl,
    attrs = {
        "src": attr.label(allow_single_file = [".proto"], mandatory = True),
        "module_prefix": attr.string(mandatory = True),
        "_protoc": attr.label(default = "@protobuf//:protoc", executable = True, cfg = "exec"),
        "_plugin": attr.label(default = "@grpc_lean_protobuf//:protoc-gen-lean4", executable = True, cfg = "exec"),
    },
)
