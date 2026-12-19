import Pb64Authz.annotations
import Protobuf.Google.plugin

open google.protobuf google.protobuf.compiler Protobuf.Encoding

-- Exercise the executable's wire boundary, including inputs protoc would
-- reject before spawning a plugin. A rejected request must emit no files.
private def run (bin : String) (req : CodeGeneratorRequest) (error := "") : IO String := do
  let bytes ← IO.ofExcept req.encode
  let child ← do
    let (input,child) ← (← IO.Process.spawn {cmd := bin, stdin := .piped, stdout := .piped}).takeStdin
    input.write bytes
    input.flush
    pure child
  let output ← child.stdout.readBinToEnd
  unless (← child.wait) == 0 do throw (IO.userError "protoc plugin failed")
  let reply ← IO.ofExcept (CodeGeneratorResponse.decode output)
  if let some why := reply.error then
    unless !error.isEmpty && why.contains error && reply.file.isEmpty do
      throw (IO.userError s!"expected '{error}', received '{why}'")
    return ""
  unless error.isEmpty do throw (IO.userError s!"expected error '{error}'")
  let #[file] := reply.file | throw (IO.userError "expected one generated file")
  let some text := file.content | throw (IO.userError "missing generated source")
  return text

private def policy (fd : FileDescriptorProto) (rules : List (String × String)) :
    IO FileDescriptorProto := do
  let auth : pb64.authz.v1.MethodAuthorization := {
    require_authenticated := true
    cel := rules.toArray.map fun (id,expression) => {id,expression} }
  let payload ← IO.ofExcept auth.encode
  let opts : MethodOptions := {«Unknown.Fields» := .ofList [(51000,#[.LEN payload])]}
  return {fd with service := fd.service.map fun s =>
    {s with method := s.method.map fun m => {m with options := some opts}}}

private def field (fd : FileDescriptorProto) (name : String) (opts : Generated.UnknownFields) : FileDescriptorProto :=
  {fd with message_type := fd.message_type.map fun (m : DescriptorProto) =>
    {m with field := m.field.map fun f =>
      if f.name == some name then {f with options := some {«Unknown.Fields» := opts}} else f}}

private def message (records : Array Record) : IO ProtoVal :=
  IO.ofExcept (ProtoVal.ofMessage ⟨records⟩)

def main (args : List String) : IO Unit := do
  let bin :: paths := args | throw (IO.userError "missing plugin")
  let mut files := #[]
  for path in paths do
    let desc ← IO.ofExcept (FileDescriptorSet.decode (← IO.FS.readBinFile path))
    files := files ++ desc.file
  -- Protoc commonly omits the syntax field for proto2. Both encodings
  -- must produce the same explicit-presence observations in a proto3 target.
  let imported : CodeGeneratorRequest := {
    file_to_generate := #["Test/imported.proto"], proto_file := files
    parameter := some "base_prefix=EdgesLean,lean4_prefix=EdgesValid" }
  let expected ← run bin imported
  for spelling in [none, some "", some "proto2"] do
    let descriptors := files.map fun file =>
      if file.name == some "Test/legacy.proto" then {file with «syntax» := spelling} else file
    unless (← run bin {imported with proto_file := descriptors}) == expected do
      throw (IO.userError "inconsistent proto2 import presence")
  let some fd := files.find? (·.name == some "Test/edges.proto") | throw (IO.userError "missing edges")
  let deps := files.filter (·.name != fd.name)
  let request (target : FileDescriptorProto) : CodeGeneratorRequest :=
    {file_to_generate := #["Test/edges.proto"], proto_file := deps.push target
     parameter := some "base_prefix=EdgesLean,lean4_prefix=EdgesValid,grpc=true"}
  let importing (target : FileDescriptorProto) : CodeGeneratorRequest :=
    {file_to_generate := #["client.proto"]
     proto_file := (deps.push target).push {
       name := some "client.proto", «syntax» := some "proto3", dependency := #["Test/edges.proto"]}
     parameter := some "base_prefix=Client,lean4_prefix=ClientValid,dep_modules=Test/edges.proto@EdgesLean@EdgesValid"}
  let reject := fun target error => discard (run bin (request target) error)
  -- Inside structure Valid.«structure», the unqualified type would make the
  -- refinement refer to itself in its own proof field.
  let emptyTransform ← message #[⟨5,.LEN "[].map(i, this).size() == 0".toUTF8⟩]
  let keyword : DescriptorProto := {
    name := some "structure", options := some {«Unknown.Fields» := .ofList [(1159,#[emptyTransform])]} }
  let code ← run bin (request {name := fd.name, «syntax» := some "proto3", message_type := #[keyword]})
  unless code.contains "Array (_root_.«structure»)" do throw (IO.userError "unqualified message carrier")
  for expr in ["dyn(this) == this", "(true ? this : dyn(this)).request.user_id == 1u",
               "dyn(this)[0].user_id == 1u"] do
    reject (← policy fd [("bad",expr)]) "this requires a field selection"
  let stringRule := fun (expr : String) => do
    let payload ← message #[⟨29,.LEN expr.toUTF8⟩]
    return field fd "label" (.ofList [(1159,#[payload])])
  for name in ["startsWith", "endsWith", "contains"] do
    reject (← stringRule s!"{name}(this, 'a')") s!"{name} requires a receiver"
    reject (← policy fd [("bad",s!"{name}('abc', 'a')")]) s!"{name} requires a receiver"
  discard <| run bin (request (← stringRule
    "size(this) == this.size() && (matches(this, 'a') || this.matches('b'))"))
  for expr in ["this in {4294967296u: true}", "this in dyn([4294967296u])",
               "this in dyn(dyn({4294967296u: true}))"] do
    let payload ← message #[⟨29,.LEN expr.toUTF8⟩]
    let target := field fd "implicit_zero" (.ofList [(1159,#[payload])])
    reject target "outside UInt32 range"
    discard <| run bin (importing target) "outside UInt32 range"
  -- Unicode White_Space includes no-break spaces, but not U+200B.
  let spaces := List.range' 0x09 5 ++ [0x20, 0x85, 0xa0, 0x1680] ++
    List.range' 0x2000 11 ++ [0x2028, 0x2029, 0x202f, 0x205f, 0x3000]
  for cp in spaces do
    let id := " " ++ String.singleton (Char.ofNat cp) ++ "\t"
    reject (← policy fd [(id,"true")]) "id must be non-empty"
  reject (← policy fd [("blank","\u00a0")]) "has an empty expression"
  discard <| run bin (request (← policy fd [("\u200b","true"), ("\u00a0owner","true")]))
  reject (← policy fd [("_","true"),("_","false")]) "duplicate CEL constraint id \"_\""
  reject (← policy fd [("a-b","true"),("a_b","false")]) "both normalize to a_b"

  -- Count individual FieldRules, including repeated.items and map.keys/values.
  let custom : Record := ⟨29,.LEN "true".toUTF8⟩
  let required : Record := ⟨25,.VARINT 1⟩
  let items : Record := ⟨18,← message #[⟨4,← message #[custom]⟩]⟩
  let two ← message #[custom,custom]
  let repeated : Record := ⟨18,← message #[⟨4,two⟩]⟩
  let keys : Record := ⟨19,← message #[⟨4,two⟩]⟩
  let values : Record := ⟨19,← message #[⟨5,two⟩]⟩
  let both : Record := ⟨19,← message #[⟨4,two⟩,⟨5,two⟩]⟩
  for (name,extra,count) in [("user_id",#[required],1), ("optional_a",#[required],1),
      ("nested",#[],1), ("child_capture",#[],1), ("nums",#[items],1), ("children",#[],1),
      ("numbers",#[repeated],2), ("keyed",#[keys],2), ("keyed",#[values],2), ("keyed",#[both],4)] do
    for total in [64,65,66] do
      let payload ← message (extra ++ Array.replicate (total - count) custom)
      let target := field fd name (.ofList [(1159,#[payload])])
      let why := if total == 64 then "" else s!"field {name}: too many constraints ({total}, maximum 64)"
      discard <| run bin (request target) why
      discard <| run bin (importing target) why

  let ignore ← message #[required,⟨27,.VARINT 3⟩] -- IGNORE_ALWAYS
  let ignored : Generated.UnknownFields := .ofList [(1159,#[ignore])]
  let populated ← message #[⟨1,← message #[]⟩]
  let empty ← message #[]
  for opts in [{},ignored] do
    discard <| run bin (request (field fd "label" (opts.insert 1160 #[empty])))
    for bad in [ProtoVal.VARINT 1, .LEN (ByteArray.mk #[10,1]), populated] do
      reject (field fd "label" (opts.insert 1160 #[bad])) "buf.validate.predefined"
  -- Extension declarations and fields in the imported rule definitions
  -- are never part of the validator's field layout.
  let ext : FieldDescriptorProto := {
    name := some "even", extendee := some ".buf.validate.UInt64Rules", number := some 1001
    label := some .LABEL_OPTIONAL, type := some .TYPE_BOOL
    options := some {«Unknown.Fields» := .ofList [(1160,#[populated])]} }
  reject {fd with extension := #[ext]} "unsupported predefined rule extension"
  let broken := deps.map fun d => if d.package == some "buf.validate" then
    field d "const" (.ofList [(1160,#[.VARINT 1])]) else d
  discard <| run bin {(request fd) with proto_file := broken.push fd} "buf.validate.predefined"
  let text ← run bin (request fd)
  -- The other conditional arm supplies the row type for this literal.
  unless text.contains "(b.tag, #[])" do throw (IO.userError "changed contextual empty list")
  let note := "field regression.v1.Capture.label: `required` on a oneof member is ignored " ++
    "(the active case already implies presence; use (buf.validate.oneof).required)"
  unless text.contains s!"/- cel2lean translation notes:\n   - {note}\n-/" do
    throw (IO.userError "missing oneof translation note")
  let skipped ← run bin (request (field fd "label" ignored))
  if skipped.contains "cel2lean translation notes" then throw (IO.userError "note on ignored member")
