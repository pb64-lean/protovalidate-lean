# protovalidate/codegen.bzl
"""lean_protovalidate_library: Lean refinement types from protovalidate CEL rules.

Mirrors grpc-lean's lean_proto_library staging: a codegen rule runs protoc with
protoc-gen-lean-protovalidate over a proto_library, then a lean_library
compiles the generated modules against the grpc-lean base types and the
Protovalidate runtime.
"""

load("@rules_lean//lean:defs.bzl", "LeanGeneratedSourceInfo", "lean_library")

def _default_module_prefix(name):
    """PascalCase a target name, matching lean_proto_library's default."""
    parts = []
    for raw in name.replace("-", "_").split("_"):
        if raw:
            parts.append(raw[0].upper() + raw[1:])
    return "".join(parts) if parts else "Proto"

def _proto_path_args(proto_info, proto_sources):
    seen = {}
    paths = []
    for path in proto_info.transitive_proto_path.to_list():
        if path not in seen:
            seen[path] = True
            paths.append(path)
    for src in proto_sources:
        if src.dirname and src.dirname not in seen:
            seen[src.dirname] = True
            paths.append(src.dirname)
    return paths

def _import_path(src, root):
    # ProtoInfo accounts for strip_import_prefix and virtual imports.
    prefix = root + "/"
    return src.path[len(prefix):] if root and root != "." and src.path.startswith(prefix) else src.path

_LeanProtovalidateGenInfo = provider(
    fields = {
        "modules": "Transitive proto import paths with their base and validator modules.",
        "visibility": "Modules visible to each owner, including its own files.",
    },
)

def _lean_protovalidate_generate_impl(ctx):
    info = ctx.attr.proto[ProtoInfo]
    if not info.direct_sources:
        fail("No proto sources found")
    prefix = ctx.attr.module_prefix
    outputs = [
        ctx.actions.declare_file(prefix.replace(".", "/") + "/" + src.basename.removesuffix(".proto") + ".lean")
        for src in info.direct_sources
    ]
    # Keep the actual module graph. A child may see only the base type
    # where another target can see both the base type and the refinement.
    deps = [dep[_LeanProtovalidateGenInfo] for dep in ctx.attr.deps]
    imports = depset(transitive = [d.modules for d in deps])
    edges = depset(transitive = [d.visibility for d in deps])
    files = [_import_path(src, info.proto_source_root) for src in info.direct_sources]
    modules = depset(
        ["{}@{}@{}".format(f, ctx.attr.base_module_prefix, prefix) for f in files],
        transitive = [imports],
    )
    visible = "@".join([m.partition("@")[0] for m in modules.to_list()])

    args = ctx.actions.args()
    args.add_all(_proto_path_args(info, info.direct_sources), format_each = "--proto_path=%s")
    args.add("--plugin=protoc-gen-lean-protovalidate=" + ctx.executable._plugin.path)
    args.add("--lean-protovalidate_out=" + outputs[0].dirname)
    args.add("--lean-protovalidate_opt=lean4_prefix={},base_prefix={}".format(prefix, ctx.attr.base_module_prefix))
    if ctx.attr.generate_grpc:
        args.add("--lean-protovalidate_opt=grpc=true")
    args.add_joined(imports, join_with = ";", format_joined = "--lean-protovalidate_opt=dep_modules=%s")
    args.add_joined(edges, join_with = ";", format_joined = "--lean-protovalidate_opt=visibility=%s")
    args.add_all(info.direct_sources)
    ctx.actions.run(
        executable = ctx.executable._protoc,
        arguments = [args],
        inputs = info.transitive_sources,
        tools = [ctx.executable._plugin],
        outputs = outputs,
        mnemonic = "ProtoGenLeanProtovalidate",
        progress_message = "Generating Lean protovalidate refinements for %s" % ctx.label,
    )
    srcs = depset(outputs)
    return [
        DefaultInfo(files = srcs),
        OutputGroupInfo(lean_srcs = srcs),
        LeanGeneratedSourceInfo(lean_srcs = srcs),
        _LeanProtovalidateGenInfo(
            modules = modules,
            visibility = depset([f + "@" + visible for f in files], transitive = [edges]),
        ),
    ]

_lean_protovalidate_generate = rule(
    implementation = _lean_protovalidate_generate_impl,
    doc = "Generates Lean refinement modules from protovalidate CEL annotations.",
    provides = [LeanGeneratedSourceInfo, _LeanProtovalidateGenInfo],
    attrs = {
        "proto": attr.label(
            doc = "The proto_library target to generate refinements for.",
            mandatory = True,
            providers = [ProtoInfo],
        ),
        "module_prefix": attr.string(
            doc = "Lean module prefix for generated modules. Defaults to PascalCase(name).",
        ),
        "base_module_prefix": attr.string(
            doc = "Module prefix used by the grpc-lean lean_proto_library for the same protos.",
            mandatory = True,
        ),
        "deps": attr.label_list(
            doc = "Codegen targets of other lean_protovalidate_library targets whose protos this target imports.",
            providers = [_LeanProtovalidateGenInfo],
        ),
        "generate_grpc": attr.bool(
            default = False,
            doc = "Generate proof-carrying companions for pb64.authz.v1 method options.",
        ),
        "_protoc": attr.label(
            default = "@protobuf//:protoc",
            executable = True,
            cfg = "exec",
        ),
        "_plugin": attr.label(
            default = Label("//cmd/protoc-gen-lean-protovalidate"),
            executable = True,
            cfg = "exec",
        ),
    },
)

def _base_target_name(label):
    name = label.split(":")[-1]
    return name.split("/")[-1]

def _gen_label(label):
    """The <name>_gen codegen target label for a lean_protovalidate_library label."""
    if ":" in label:
        return label + "_gen"
    if "//" in label:
        return label + ":" + label.rsplit("/", 1)[-1] + "_gen"
    return label + "_gen"

def lean_protovalidate_library(
        name,
        proto,
        lean_proto,
        module_prefix = None,
        base_module_prefix = None,
        valid_deps = None,
        deps = None,
        visibility = None,
        _generate_grpc = False,
        **kwargs):
    """Generates and compiles Lean refinement types for protovalidate CEL rules.

    Args:
        name: Target name; also the default source of the module prefix
            (PascalCase(name), e.g. shipping_valid -> ShippingValid.shipping).
        proto: proto_library with the annotated protos (its deps must include
            protovalidate's validate_proto).
        lean_proto: the grpc-lean lean_proto_library for the same protos; the
            generated refinements import and wrap its types.
        module_prefix: override the Lean module prefix.
        base_module_prefix: module prefix of lean_proto's generated modules;
            defaults to PascalCase(lean_proto target name), matching
            lean_proto_library's own default. Pass explicitly if the base set
            a custom module_prefix.
        valid_deps: other lean_protovalidate_library targets whose protos this
            target's protos import; generated cross-target validated
            references resolve to those targets' module prefixes.
        deps: extra Lean deps for the compiled library.
        visibility: standard visibility.
        **kwargs: forwarded to the underlying lean_library.
    """
    if not base_module_prefix:
        base_module_prefix = _default_module_prefix(_base_target_name(lean_proto))

    gen_name = name + "_gen"
    _lean_protovalidate_generate(
        name = gen_name,
        proto = proto,
        # Resolve the default here so it derives from the user-facing target
        # name, not the internal "<name>_gen" codegen target.
        module_prefix = module_prefix or _default_module_prefix(name),
        base_module_prefix = base_module_prefix,
        deps = [_gen_label(d) for d in (valid_deps or [])],
        generate_grpc = _generate_grpc,
        # Same visibility as the library so downstream valid_deps can read
        # this target's provider across packages.
        visibility = visibility,
    )

    lean_deps = [
        lean_proto,
        Label("//lean:protovalidate_elaborator"),
    ]
    if _generate_grpc:
        lean_deps = lean_deps + [
            Label("//lean:protovalidate_authz_runtime"),
            Label("//proto/pb64/authz/v1:principal_lean"),
            Label("//proto/pb64/authz/v1:principal_valid"),
        ]
    if valid_deps:
        lean_deps = lean_deps + valid_deps
    if deps:
        lean_deps = lean_deps + deps

    lean_library(
        name = name,
        srcs = [":" + gen_name],
        strip_module_prefix = native.package_name(),
        deps = lean_deps,
        visibility = visibility,
        **kwargs
    )

def lean_protovalidate_grpc_library(
        name,
        proto,
        lean_proto,
        module_prefix = None,
        base_module_prefix = None,
        valid_deps = None,
        deps = None,
        visibility = None,
        **kwargs):
    """Generate message refinements plus proof-carrying authorized services.

    The signature mirrors lean_protovalidate_library. Methods annotated with
    `(pb64.authz.v1.method)` authenticate a shared validated Principal at
    END_HEADERS and expose private-constructor Call capabilities to handlers.
    """
    lean_protovalidate_library(
        name = name,
        proto = proto,
        lean_proto = lean_proto,
        module_prefix = module_prefix,
        base_module_prefix = base_module_prefix,
        valid_deps = valid_deps,
        deps = deps,
        visibility = visibility,
        _generate_grpc = True,
        **kwargs
    )
