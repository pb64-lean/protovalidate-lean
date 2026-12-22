import Test.SchemaFingerprint
import Lean.Data.Json
import Protovalidate.Codegen.Plugin
import CommonUtils.Codecs.Base64

open google.protobuf google.protobuf.compiler Protovalidate.Codegen

-- Regenerated bootstrap enums must reduce through the module boundary.
example : Edition.«Default.Value».toInt32 = 0 := rfl
example : Edition.fromInt32 999 = .EDITION_PROTO3 := rfl
example : (Edition.fromInt32 17).isKnown = false := rfl

private def expect (ok : Bool) (why : String) : Except String Unit :=
  unless ok do throw why

private def decodeRequest (wire : String) : Except String CodeGeneratorRequest := do
  -- Protobuf accepts whitespace and ignores unused bits in the last sextet.
  let text := String.ofList (wire.toList.filter (!·.isWhitespace))
  let some bytes := CommonUtils.Codecs.Base64.decode? { strict := false } text
    | throw "invalid base64 request"
  CodeGeneratorRequest.decode bytes |>.mapError toString

private def plugin (wire : String) (defs : Array FileDescriptorProto) (grpc : Bool)
    (imports : Array String) : Except String String := do
  let req ← decodeRequest wire
  let deps := ";".intercalate (imports.toList.map (· ++ "@External@ExternalValid"))
  -- The external child was generated with a base-only Principal, even
  -- when its parent imports a validator for that very same proto.
  let visibility := if imports.contains "external/child.proto" then ",visibility=external/child.proto" else ""
  let params := s!"base_prefix=Example,lean4_prefix=ExampleValid,grpc={grpc},dep_modules={deps}{visibility}"
  let req := {req with proto_file := defs ++ req.proto_file, parameter := some params}
  let reply := response (← req.encode |>.mapError toString)
  let reply ← CodeGeneratorResponse.decode (← reply.encode |>.mapError toString) |>.mapError toString
  if let some why := reply.error then throw why
  expect (reply.supported_features == some 1 && reply.file.size == req.file_to_generate.size)
    "invalid plugin response"
  return "\n".intercalate (reply.file.toList.filterMap (·.content))

private def emitted (name text : String) (imports : Array String) : Except String Unit := do
  let check (s : String) (yes := true) :=
    expect (text.contains s == yes) s!"{name}: expected {s} present={yes}"
  let require := fun (items : List String) => items.forM (check · true)
  match name with
  | "TestAuthorizedUnaryGeneration" =>
    require ["structure ExampleService.CreatePolicy",
      "Cel.containsBy (fun a b => a == b) \"editor\" (Cel.toList principal.toBase.roles)",
      "structure ExampleService.CreateCall where\n  private mk ::",
      "Except Grpc.DuplicateMethod Grpc.Registry","ensureMethodsAvailable #[",
      "registerAuthenticatedUnaryCodec","Authz.authorize"]
  | "TestAuthenticationOnlyMethodGeneration" =>
    require ["abbrev ExampleService.CreatePolicy",": Prop := True",".ok True.intro"]
  | "TestContainerAuthorizationProjections" =>
    require ["i.optional_a.isSome",
      "(i.optional_a.getD _root_.Inhabited.default) = (i.optional_b.getD _root_.Inhabited.default)",
      ").optional_a.getD _root_.Inhabited.default"]
    check ".getD default" false
  | "TestMethodPolicyRuleNamesAvoidGeneratedDeclarationsAndParameters" =>
    require (["mk","principal","request","rec","noConfusion"].map (· ++ "_1 : True"))
  | "TestAuthorizedServerStreamingGeneration" =>
    require ["Grpc.TypedServerStreamingStreamHandler ExampleService.CreateCall",
      "registerAuthenticatedServerStreamingStreamCodec"]
  | "TestProtectedRuleFreeExternalInputMayRemainBase" => check "_root_.external.v1.ExternalRequest"
  | "TestPublicRPCRequiresImportedValidation" =>
    let streaming := text.contains "handleExchange" || text.contains "handleUpload"
    check ((if streaming then "request.mapM (" else "") ++
      "Protovalidate.Authz.validateRequest _root_.common.v1.Valid.Money.validate")
  | "TestBooleanPredicatesAndShorthandIDs" =>
    require ["⟨\"ready\", \"this\",","⟨\"\", \"this.enabled\",","⟨\"\", \"!this.disabled\","]
  | "TestSchemaCELValueBinder" =>
    require ["pv_cel Request.schemaCel1_0","(value : Array (UInt64))","∀ value_1 ∈ value, value_1 >"]
  | "TestOptionalProjections" =>
    require [".name.getD _root_.Inhabited.default).startsWith \"a\"",
      ".optional_a.getD _root_.Inhabited.default",".optional_b.getD _root_.Inhabited.default",
      ".optional_a.isSome",".optional_b.isSome","pv_cel Request.schemaCel2_0"]
    check ".getD default" false
  | "TestIgnoredProofRequirements" =>
    require ["pv_bridge Request","plain []"]
    for s in ["recognized","Compiler.Floating","boundOrder","pattern","#guard Cel.Regex"] do check s false
  | "TestImportedBaseObservations" =>
    require ["ExampleValid.nested_service.Imported.external.v1.Child.schemaValue","pv_bridge RootRequest"]
    check "external.v1.Valid.Child" false
  | "TestImportedValidatorUsesItsOwnBaseObservations" =>
    if imports.isEmpty then
      check "ExampleValid.child.Imported.pb64.authz.v1.Principal.SchemaDefaults native"
    else
      let parent := "ExampleValid.nested_service.Imported.pb64.authz.v1.Principal"
      check ("pv_object _root_." ++ parent) (!imports.contains "pb64/authz/v1/principal.proto")
      check "ExternalValid.child.Imported.pb64.authz.v1.Principal.SchemaDefaults native"
      check (parent ++ ".SchemaDefaults native") false
      check "pb64.authz.v1.Valid.Principal.SchemaDefaults native" false
  | "TestTransitiveObservationImports" =>
    check "pb64.authz.v1.Valid.Principal.schemaValue"
    expect ((text.splitOn "public import ExternalValid.principal\n").length == 2) "duplicate import"
  | "TestImplicitFloatPresence" =>
    require ["(\"reading\", (v.reading.toBits != 0),",": (reading.toBits != 0)"]
  | _ => throw s!"unmapped successful request {name}"

private def messageCarriers (defs : Array FileDescriptorProto) (wire : String) : Except String Unit := do
  let req ← decodeRequest wire
  let cat ← Catalog.ofRequest {req with proto_file := defs ++ req.proto_file}
  let ctx := cat.context (.msg "example.v1.Request")
  let field (owner key : String) : Except String CEL.Field :=
    if owner == "example.v1.Request" && key == "responses" then
      .ok {name := key, ty := .seq (.msg "example.v1.Response"), protobuf := true}
    else ctx.field owner key
  let ctx := {ctx with field}
  let expr ← CEL.parse "(true ? dyn(this.items) : this.responses).size() == 0"
  let .error reason := CEL.check ctx expr | throw "mixed message types accepted"
  expect (reason.contains "example.v1.Item and example.v1.Response") reason

private def replay (defs : Array FileDescriptorProto) (row : Array Lean.Json) : Except String Unit := do
  let name ← (row.getD 0 .null).getStr?
  let grpc ← (row.getD 1 .null).getBool?
  let imports ← Lean.fromJson? (row.getD 2 .null)
  let wire ← (row.getD 3 .null).getStr?
  let err ← (row.getD 4 .null).getStr?
  let mut registry := defs
  if name == "TestUnsupportedPredefinedRule" then
    let .error why := plugin wire defs grpc imports | throw "unregistered rule accepted"
    expect (why.contains "unknown rule fields") why
    let ext : FieldDescriptorProto := { (default : FieldDescriptorProto) with
      name := some "even", extendee := some ".buf.validate.UInt64Rules", number := some 1001
      label := some .LABEL_OPTIONAL, type := some .TYPE_BOOL }
    registry := defs.push { (default : FileDescriptorProto) with
      name := some "custom.proto", package := some "custom", «syntax» := some "proto2"
      dependency := #["buf/validate/validate.proto"], extension := #[ext] }
  match plugin wire registry grpc imports with
  | .ok contents =>
    expect err.isEmpty s!"{name}: expected error {err}"
    emitted name contents imports
    if name == "TestContainerAuthorizationProjections" then messageCarriers defs wire
  | .error reason =>
    if err.isEmpty then throw s!"{name}: unexpected error {reason}"
    let categories := ["lean_protovalidate_grpc_library","valid_deps","client-streaming",
      "bidirectional-streaming","require_authenticated","duplicate CEL","both normalize",
      "empty expression","free identifier","now","missing","predefined rule extension"]
    let category := (categories.find? (fun k => err.contains k)).getD "expected boolean"
    expect (reason.contains category) s!"{name}: {reason}, expected {err}"

private def testOptions (cat : Catalog) : Except String Unit := do
  let field := fun (data : Array (Array UInt8)) =>
    cat.annotation .field (Std.HashMap.ofList [(1159, data.map (fun b => .LEN (ByteSlice.ofByteArray ⟨b⟩)))])
  -- UInt64Rules.const = 0, then packed and unpacked occurrences of in.
  let some rules ← field #[#[50,2,8,0], #[50,6,50,2,1,2,48,3]]
    | throw "missing field options"
  let some plan ← rules.standard cat .u64 | throw "missing uint64 rules"
  let .unsigned ns := plan.source | throw "wrong uint64 rule type"
  expect (ns.constant == some 0 && ns.inside == [1,2,3]) "lost zero, merge or packed elements"
  let some rules ← field #[#[106,2,8,0]] | throw "missing bool rules"
  let some plan ← rules.standard cat .bool | throw "missing explicit false"
  expect (plan.source matches .boolean (some false)) "lost explicit false"
  -- Unknown fields inside an ignored item must be rejected before lowering.
  for wire in [#[50,2,8], #[50,2,8,128], #[50,2,74,0], #[216,1,2],
      #[216,1,3,146,1,7,34,5,50,3,200,62,1]] do
    expect (field #[wire]).toOption.isNone s!"bad rule wire accepted {wire}"
  for bad in [Protobuf.Encoding.ProtoVal.VARINT 1, .GROUPED ⟨#[]⟩] do
    expect (cat.annotation .field (Std.HashMap.ofList [(1159,#[bad])])).toOption.isNone
      "accepted malformed FieldOptions"
  let params := "base_prefix=Base,lean4_prefix=Valid,grpc=true,dep_modules=x@X@Y;y@A@B"
  let cfg ← Config.parse params
  expect (cfg.grpc && cfg.imports.size == 2) "lost dependency modules"
  for (expected,values) in [(true,["1","t","T","true","True","TRUE"]),
                            (false,["0","f","F","false","False","FALSE"])] do
    for value in values do
      let parsed ← Config.parse s!"base_prefix=Base,lean4_prefix=Valid,grpc={value}"
      expect (parsed.grpc == expected) s!"grpc={value}"
  for suffix in [",grpc=no",",grpc=tRuE",",grpc=",",invalid=true",",dep_modules=x@Q@Z",",dep_modules=x@Q"] do
    expect (Config.parse (params ++ suffix)).toOption.isNone "invalid configuration accepted"
  expect ((checkChain 64).isOk && (checkChain 65).toOption.isNone) "chain length bound changed"
  for (stem,quoted) in [("principal","principal"),("filename-with-dash","«filename-with-dash»"),
      ("if","«if»"),("7field","«7field»"),("nested.name","«nested.name»")] do
    expect (protoModule "Base" s!"schema/{stem}.proto" == "Base." ++ quoted) stem
  for (n,want) in [("toMessage","toMessage_"),("fromMessage","fromMessage_"),("builder","builder_"),
      ("fromMessage?","«fromMessage?_»"),("merge","merge_"),("decoder?","«decoder?_»"),
      ("decoder_rep","decoder_rep_"),("decoder_rep_packed","decoder_rep_packed_"),
      ("Default.Value","«Default.Value_»"),("Unknown.Fields","«Unknown.Fields_»"),
      ("encode","encode_"),("decode","decode_"),("Encode","Encode"),("encode_","encode_"),
      ("decoder","decoder"),("validate","validate"),("forall","«forall»")] do
    expect (CEL.ident (Protobuf.Codegen.sanitizeFieldName n) == want) s!"base field {n}"
  expect (ruleName "9-a" 7 == "rule_9_a" && ruleName "_" 7 == "rule_7") "rule names"
  for (n,want) in [("if","if"),("validate","validate_2"),("mk","mk_1"),("schemaValue","rule_schemaValue")] do
    expect (Emit.ruleField ["validate_1"] n 0 == want) s!"message rule {n}"
  for (n,want) in [("validate","field_validate_1"),("field_validate","field_validate"),
      ("toBase","field_toBase"),("schemaValue","field_schemaValue"),
      ("checkPred","field_checkPred"),("forall","«forall»")] do
    expect (Emit.memberName ["validate","field_validate"] n == want) s!"validator field {n}"
  let text := "\u0008\u000c\u001f\u007f\nλ\"\\"
  expect (CEL.quote text == "\"\\u0008\\u000c\\u001f\\u007f\\nλ\\\"\\\\\"") "unsafe Lean literal"
  for (n,want) in [("toInt32","toInt32_"),("fromInt32","fromInt32_"),("builder","builder_"),
      ("decoder?","«decoder?_»"),("decoder_rep","decoder_rep_"),
      ("decoder_rep_packed","decoder_rep_packed_"),("Default.Value","«Default.Value_»"),
      ("Unknown.Value","«Unknown.Value_»"),("builder_","builder_"),("encode","encode"),
      ("merge","merge"),("forall","«forall»"),("__","«__»")] do
    expect (CEL.ident (Protobuf.Codegen.sanitizeEnumValueName n) == want) s!"enum name {n}"

private def testAnnotations (cat : Catalog) : Except String Unit := do
  let ids := fun (k : String) (ty : CEL.Ty) (entries : Array (String × OptionValue)) => do
    let rules := OptionValue.object "" #[(k,.object "" entries)]
    let some plan ← rules.standard cat ty | throw "missing standard rule"
    return plan.ids
  for (kind,ty,values) in [
      ("int64", CEL.Ty.i64, [OptionValue.signed (-(2^63)),.signed (2^53),.signed (2^53+1),.signed (2^63-1)]),
      ("uint64", .u64, [.unsigned 0,.unsigned (2^64-2),.unsigned (2^64-1)]),
      ("double", .f64, [.double 0x8000000000000000,.double 1,.double 0x7ff0000000000000]),
      ("float", .f32, [.float 0,.float 1,.float 0x7f800000]),
      ("timestamp",.timestamp,[.object "" #[("seconds",.signed (-1))],.object "" #[("nanos",.signed 1)]]),
      ("duration",.duration,[.object "" #[("nanos",.signed (-1))],.object "" #[("seconds",.signed 1)]])] do
    for (lo,i) in values.zipIdx do
      for (hi,j) in values.zipIdx do
        for gt in ["gt","gte"] do
          for lt in ["lt","lte"] do
            let suffix := if i > j then "_exclusive" else ""
            let key := s!"{kind}.{gt}_{lt}{suffix}"
            expect ((← ids kind ty #[(lt,hi),(gt,lo)]) == [{id := key}]) s!"range {key}"
  let some f ← (OptionValue.object "" #[("double",.object "" #[("const",.double 0x7ff8000000000042)])]).standard cat .f64
    | throw "missing double constant"
  let .double rules _ := f.source | throw "wrong double type"
  expect (rules.constant == some 0x7ff8000000000042) "lost NaN payload"
  for (bits,desc) in [(0x7ff0000000000000,"+Inf"),(0xfff0000000000000,"-Inf"),(0xfff8000000000042,"NaN")] do
    let some spec ← (OptionValue.object "" #[("double",.object "" #[("gt",.double bits)])]).standard cat .f64
      | throw "missing double bound"
    let [r] ← Emit.standardRules cat .f64 "reading" spec | throw "double.gt"
    expect (r.id == "double.gt" && r.prop == "reading > " ++ CEL.floatText bits &&
      r.message == "value must be > " ++ desc) s!"double.gt: {r.prop}, {r.message}"
  for (format,_) in Protovalidate.Schema.Program.formats do
    let id := "string." ++ format
    let emptyId := if format == "uri_ref" then none else some (id ++ "_empty")
    expect ((← ids "string" .string #[(format,.bool true)]) == [{id,emptyId}]) id
    expect (← ids "string" .string #[(format,.bool false)]).isEmpty id
  expect (ids "repeated" (.seq (.msg "X")) #[("unique",.bool true)]).toOption.isNone "message unique"
  expect (ids "string" .string #[("pattern",.text "(?i)foo")]).toOption.isNone "invalid RE2 accepted"

private def testExamples (files : Array FileDescriptorProto) (baseline : Array String) : Except String Unit := do
  let targets := files.filterMap fun f => f.name.filter fun s =>
    s.startsWith "examples/" || s == "pb64/authz/v1/principal.proto"
  expect (targets.size == 12) s!"expected 12 source descriptors, got {targets}"
  let req : CodeGeneratorRequest := { (default : CodeGeneratorRequest) with
    proto_file := files, file_to_generate := targets
    parameter := some "base_prefix=Sample,lean4_prefix=Valid,grpc=true" }
  let sample := { (default : FileDescriptorProto) with name := targets[0]?, «syntax» := some "proto3" }
  let req := { req with source_file_descriptors := #[sample] }
  for bad in [{req with file_to_generate := #["absent"]},
              {req with file_to_generate := targets ++ targets},
              {req with proto_file := files ++ files}] do
    expect (Catalog.ofRequest bad).toOption.isNone "malformed request accepted"
  let (cfg,cat) ← Catalog.decode (← req.encode |>.mapError toString)
  testOptions cat
  testAnnotations cat
  let result ← cat.analyze cfg
  let schemas ← result.schemas
  let mut observed := #[]
  for (name, rules) in schemas do
    if name != "google.protobuf.Timestamp" then
      observed := observed.push s!"{name}\t{hash (schemaText rules)}"
  expect (baseline.size == 55 && baseline == observed.qsort (· < ·))
    s!"schema source changed: {observed.filter (!baseline.contains ·)}"
  let mut predefined := 0
  for n in cat.order do
    let m ← cat.message n
    for f in m.desc.field do
      if (← cat.annotation .predefined (f.options.getD default).«Unknown.Fields»).isSome then
        predefined := predefined + 1
  expect (predefined == 181) s!"expected 181 built-in annotations, got {predefined}"
  let mut custom := #[]
  let mut items := #[]
  for (_,m) in result.messages do
    custom := custom ++ m.custom
    for f in m.fields do
      custom := custom ++ f.checks.custom
      for (_,c) in f.items do items := items ++ c.custom
  let auth := result.methods.filterMap (·.policy)
  for rule in custom ++ items ++ auth.flatten do
    let t ← CEL.translate rule.checked
    expect (t.code.ty == .bool && t.warnings.isEmpty) s!"ill-typed rule {rule.id}"
  let summary := (result.messages.size,result.validated.size,custom.size,items.size,
                  result.methods.size,auth.size,auth.flatten.size)
  expect (summary == (56,40,72,3,8,6,11)) s!"example coverage changed: {summary}"

/-- The synthetic requests originally passed the extension registry separately.
Attach only those descriptor definitions. Keep their original Principal type. -/
private def definitions (files : Array FileDescriptorProto) :=
  files.filter fun f => f.name.any fun n => n.startsWith "google/" || n.startsWith "buf/" ||
    n == "pb64/authz/v1/annotations.proto"

def main (args : List String) : IO Unit := do
  let path :: baseline :: sources := args | throw (IO.userError "requests.jsonl, schemas.tsv and descriptor sets required")
  let mut files := #[]
  for file in sources do
    let .ok defs := FileDescriptorSet.decode (← IO.FS.readBinFile file)
      | throw (IO.userError s!"invalid descriptor set {file}")
    files := files ++ defs.file
  let defs := definitions files
  let mut errors := 0
  let rows ← IO.FS.lines path
  for row in rows do
    if let .error reason := Lean.Json.parse row >>= Lean.fromJson? >>= replay defs then
      IO.eprintln reason
      errors := errors + 1
  if let .error reason := testExamples files (← IO.FS.lines baseline) then
    IO.eprintln reason
    errors := errors + 1
  unless errors == 0 && rows.size == 43 do throw (IO.userError s!"{errors} failed, {rows.size} requests")
  IO.println "43 requests and 55 example schemas passed"
