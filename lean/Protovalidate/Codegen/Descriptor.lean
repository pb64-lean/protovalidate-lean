module

public import Protobuf.Google.plugin
public import Protobuf.Codegen.Model
import Protovalidate.Codegen.Arguments

/-! Index by canonical proto paths and fully qualified protobuf names. Always
keep the raw descriptors for the independent source observation. -/

namespace Protovalidate.Codegen

open google.protobuf google.protobuf.compiler

public abbrev Table (α : Type) := Std.HashMap String α

public def fullName (s : String) := (s.dropPrefix ".").toString
public def qualify (scope name : String) :=
  if scope.isEmpty then name else scope ++ "." ++ name

public structure Modules where
  base : String
  valid : String
  deriving BEq, Inhabited

public def protoModule (ns path : String) : String :=
  let file := ((path.splitOn "/").getLastD path).dropSuffix ".proto"
  Protobuf.Codegen.quoteParts (ns.splitOn "." ++ [file.toString])

public structure Config where
  modules : Modules
  grpc : Bool := false
  imports : Table Modules := {}
  /-- Import visibility at a dependency, for base-only observations. -/
  visible : Table (List String) := {}

public def Config.parse (text : String) : Except String Config := do
  let mut cfg : Config := { modules := default }
  for opt in text.splitOn "," do
    match opt.splitOn "=" with
    | ["lean4_prefix", name] => cfg := { cfg with modules.valid := name }
    | ["base_prefix", name] => cfg := { cfg with modules.base := name }
    | ["grpc", value] =>
      let some grpc := flagBool? value | throw "grpc requires true or false"
      cfg := { cfg with grpc }
    | ["dep_modules", ""] => pure ()
    | ["visibility", value] =>
      for entry in value.splitOn ";" do
        let file :: deps := entry.splitOn "@" | throw "missing module path"
        if file.isEmpty || deps.any String.isEmpty then throw s!"invalid dependency paths {entry}"
        if let some prev := cfg.visible[file]? then
          if prev != deps then throw s!"conflicting dependency paths for {file}"
        cfg := {cfg with visible := cfg.visible.insert file deps}
    | ["dep_modules", value] =>
      for entry in value.splitOn ";" do
        let [file, base, valid] := entry.splitOn "@" | throw s!"invalid dep_modules entry {entry}"
        if file.isEmpty || base.isEmpty || valid.isEmpty then throw s!"invalid dep_modules entry {entry}"
        if let some prev := cfg.imports[file]? then
          if prev != ⟨base, valid⟩ then throw s!"conflicting modules for {file}"
        cfg := {cfg with imports := cfg.imports.insert file ⟨base, valid⟩}
    | [""] => pure ()
    | _ => throw s!"unknown generator option {opt}"
  if cfg.modules.valid.isEmpty then throw "lean4_prefix option is required"
  if cfg.modules.base.isEmpty then throw "base_prefix option is required"
  return cfg

public structure MessageInfo where
  file : String
  name : String
  desc : DescriptorProto

public def MessageInfo.isMapEntry (m : MessageInfo) :=
  Protobuf.Codegen.Analyze.isMapEntryMessage m.desc

public def MessageInfo.field? (m : MessageInfo) (name : String) :=
  m.desc.field.find? (·.name == some name)

/-- The synthetic oneof of a proto3 optional never has a sum in Lean. -/
public def MessageInfo.oneof? (m : MessageInfo) (field : FieldDescriptorProto) :
    Option OneofDescriptorProto := do
  guard (!field.proto3_optional.getD false)
  let i ← field.oneof_index
  m.desc.oneof_decl[i.toUInt32.toNat]?

public structure Catalog where
  files : Table FileDescriptorProto := {}
  targets : Array String := #[]
  messages : Table MessageInfo := {}
  order : Array String := #[]
  enums : Table EnumDescriptorProto := {}
  enumFiles : Table String := {}
  extensions : Std.HashMap (String × Nat) (String × FieldDescriptorProto) := {}

namespace Catalog

private def addTypes (cat : Catalog) (file scope : String)
    (enums : Array EnumDescriptorProto) (exts : Array FieldDescriptorProto) :
    Except String Catalog := do
  let mut out := cat
  for e in enums do
    let some short := e.name | throw s!"missing enum name in {scope}"
    let name := qualify scope short
    if out.enums.contains name || out.messages.contains name then throw s!"duplicate type {name}"
    out := {out with enums := out.enums.insert name e, enumFiles := out.enumFiles.insert name file}
  for e in exts do
    let (some short, some parent, some num) := (e.name,e.extendee,e.number)
      | throw s!"invalid extension declaration in {scope}"
    let key := (fullName parent, num.toUInt32.toNat)
    if out.extensions.contains key then throw s!"duplicate extension {parent}#{num}"
    out := {out with extensions := out.extensions.insert key (qualify scope short,e)}
  return out

private def addMessage (cat : Catalog) (file scope : String) (m : DescriptorProto) :
    Except String Catalog := do
  let some short := m.name | throw s!"missing message name in {file}"
  let name := qualify scope short
  if cat.messages.contains name || cat.enums.contains name then throw s!"duplicate type {name}"
  let mut out ← addTypes {cat with messages := cat.messages.insert name ⟨file,name,m⟩, order := cat.order.push name} file name m.enum_type m.extension
  for child in m.nested_type.attach do
    out ← addMessage out file name child.val
  return out
termination_by sizeOf m
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases m
  simp at *
  omega

public def ofRequest (request : CodeGeneratorRequest) : Except String Catalog := do
  -- Both annotation families have runtime retention. Like protogen, take
  -- schema and options from proto_file, never from a second copy of a target.
  let mut cat : Catalog := { targets := request.file_to_generate }
  for fd in request.proto_file do
    let some name := fd.name | throw "unnamed proto file"
    if cat.files.contains name then throw s!"duplicate file {name}"
    cat := { cat with files := cat.files.insert name fd }
    let scope := fd.package.getD ""
    cat ← addTypes cat name scope fd.enum_type fd.extension
    for m in fd.message_type do cat ← addMessage cat name scope m
  let mut seen := #[]
  for path in cat.targets do
    let some fd := cat.files[path]? | throw s!"missing target {path}"
    if seen.contains path then throw s!"duplicate target {path}"
    seen := seen.push path
    if fd.syntax != some "proto3" then throw s!"{path}: only proto3 targets are supported"
  for (path,file) in cat.files do
    for dep in file.dependency do
      unless cat.files.contains dep do throw s!"{path}: missing import {dep}"
  return cat

public def decode (bytes : ByteArray) : Except String (Config × Catalog) := do
  let req ← CodeGeneratorRequest.decode bytes |>.mapError toString
  return (← Config.parse (req.parameter.getD ""), ← ofRequest req)

public def message (cat : Catalog) (name : String) : Except String MessageInfo := do
  let some m := cat.messages[fullName name]? | throw s!"unresolved message {name}"
  return m

public def mapEntry? (cat : Catalog) (f : FieldDescriptorProto) : Option MessageInfo := do
  guard (f.label == some .LABEL_REPEATED && f.type == some .TYPE_MESSAGE)
  let m ← cat.messages[fullName (← f.type_name)]?
  guard m.isMapEntry
  return m

end Catalog
end Protovalidate.Codegen
