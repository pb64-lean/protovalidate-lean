import Lake
open Lake DSL

package «protovalidate-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"

require «rules-lean-grpc» from git
  "https://github.com/pb64-lean/grpc-lean.git" @
    "4f64dbc49dcd8567b8591c0feebc077744d7c69b"

-- grpc-lean's base messages import Grpc. Its Lake editor model omits the
-- transport's native adapter. Only link it for applications using those messages.
target http2Posix pkg : System.FilePath := do
  let some http2 ← findPackageByName? `«http2-lean» | error "missing http2-lean"
  let dir := http2.dir / "native"
  let src ← inputTextFile (dir / "http2_posix.c")
  let hdr ← inputTextFile (dir / "http2_posix.h")
  let leanInclude ← getLeanIncludeDir
  let cc := (← IO.getEnv "CC").getD "cc"
  let obj ← buildO (pkg.buildDir / "http2_posix.o") (src.zipWith (fun c _ => c) hdr)
    #["-I", leanInclude.toString] #["-fPIC", "-O2"] cc (extraDepTrace := getLeanTrace)
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "http2_posix") #[obj]

@[default_target]
lean_lib Protovalidate where
  srcDir := "lean"
  roots := #[`Protovalidate.Authz, `Protovalidate.Validator]
  moreLinkObjs := #[http2Posix]

@[default_target]
lean_lib ProtovalidateSemantics where
  srcDir := "lean"
  globs := #[.one `Protovalidate.Runtime, .andSubmodules `Protovalidate.Cel,
    .submodules `Protovalidate.Schema]

@[default_target]
lean_lib ProtovalidateCodegen where
  srcDir := "lean"
  globs := #[.submodules `Protovalidate.Codegen]

-- Checked against fresh protoc outputs by //Test:authz_freshness_test.
@[default_target]
lean_lib Pb64AuthzGenerated where
  srcDir := "generated"
  globs := #[.submodules `Pb64Authz]
  moreLinkObjs := #[http2Posix]

@[default_target]
lean_lib Pb64AuthzValidGenerated where
  srcDir := "generated"
  globs := #[.submodules `Pb64AuthzValid]

@[default_target]
lean_exe cel2lean where
  srcDir := "cmd/cel2lean"
  root := `Main

@[default_target]
lean_exe «protoc-gen-lean-protovalidate» where
  srcDir := "cmd/protoc-gen-lean-protovalidate"
  root := `ProtovalidatePlugin

lean_lib SourceCertificates where
  srcDir := "cmd/sourcecert"
  roots := #[`SourceFixtures, `SourceCertificates]

lean_exe lakeAuthz where
  srcDir := "Test"
  root := `LakeAuthz
