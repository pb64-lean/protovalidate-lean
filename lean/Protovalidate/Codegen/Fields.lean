module

public import Protovalidate.Codegen.Options
public import Protovalidate.Codegen.Types
public import Protovalidate.Schema.Structure

namespace Protovalidate.Codegen
open google.protobuf Schema

public def OptionValue.ignoreMode (v : OptionValue) : Except String Ignore := do
  if v.ignore == 0 then return .unspecified
  if v.ignore == 1 then return .ifZeroValue
  if v.ignore == 3 then return .always
  throw s!"unsupported ignore mode {v.ignore}"

private def kind (cat : Catalog) (f : FieldDescriptorProto) : Except String Kind := do
  let name := fullName (f.type_name.getD "")
  match ← Protobuf.Codegen.Analyze.valueType f with
  | .message .. => discard <| cat.message name; return .message name
  | .enum _ =>
    unless cat.enums.contains name do throw s!"unknown enum {name}"
    return .enumeration name
  | .scalar s =>
    return match s with
      | .double => .double | .float => .float | .string => .string
      | .bool => .bool | .bytes => .bytes
      | .int32 => .int32 | .int64 => .int64 | .uint32 => .uint32 | .uint64 => .uint64
      | .sint32 => .sint32 | .sint64 => .sint64 | .fixed32 => .fixed32 | .fixed64 => .fixed64
      | .sfixed32 => .sfixed32 | .sfixed64 => .sfixed64

public def carrier : Kind → CEL.Ty
  | .int32 | .sint32 | .sfixed32 => .i32
  | .int64 | .sint64 | .sfixed64 => .i64
  | .uint32 | .fixed32 => .u32
  | .uint64 | .fixed64 => .u64
  | .double => .f64 | .float => .f32 | .string => .string | .bool => .bool | .bytes => .bytes
  | .enumeration name => .enum name
  | .message "google.protobuf.Timestamp" => .timestamp
  | .message "google.protobuf.Duration" => .duration
  | .message name => .nominal name

-- The declaring file governs storage, even for a nested message reached
-- through a proto3 import. Protoc omits syntax for proto2 descriptors.
public def Catalog.syntaxOf (cat : Catalog) (owner : MessageInfo) : String :=
  (cat.files[owner.file]?.bind (·.syntax)).getD ""

public def Catalog.schemaField (cat : Catalog) (owner : MessageInfo) (f : FieldDescriptorProto)
    (rules : OptionValue) : Except String Schema.Field := do
  let (some name,some number) := (f.name,f.number) | throw "field needs a name and number"
  unless 0 < number do throw s!"invalid field number {number}"
  let base ← kind cat f
  let oneof := (owner.oneof? f).bind (·.name)
  let proto2 := cat.syntaxOf owner matches "" | "proto2"
  let (cardinality,hasPresence) ←
    if let some entry := cat.mapEntry? f then do
      let (some k,some v) := (entry.field? "key",entry.field? "value")
        | throw s!"invalid map {entry.name}"
      pure (Cardinality.map (← kind cat k) (← kind cat v),false)
    else if f.label == some .LABEL_REPEATED then pure (.repeated,false)
    else pure (.singular, proto2 || oneof.isSome ||
      f.proto3_optional.getD false || f.type == some .TYPE_MESSAGE)
  return { number := number.toUInt32.toNat, name, kind := base, cardinality, hasPresence, oneof
           required := rules.flag "required", ignore := ← rules.ignoreMode
           ignoreSpecified := rules.has "ignore" }

public def projection (field : Schema.Field) (owner : Option MessageInfo := none) : CEL.Field :=
  let ty := match field.cardinality with
    | .singular => carrier field.kind
    | .repeated => .seq (carrier field.kind)
    | .map k v => .map (carrier k) (carrier v)
  let soleArm := field.oneof.any fun key => owner.any fun m =>
    m.desc.field.countP (fun f => ((m.oneof? f).bind (·.name)) == some key) == 1
  -- A proto2 required scalar has descriptor presence, but the base
  -- decoder enforces it on the wire and stores the payload directly.
  let requiredScalar := field.hasPresence && owner.any fun m => (m.field? field.name).any fun f =>
    f.label == some .LABEL_REQUIRED && f.type != some .TYPE_MESSAGE
  -- The protobuf generator sanitizes ordinary fields and constructors.
  -- A oneof group keeps its descriptor name, quoted as a Lean identifier.
  { ty, soleArm, name := Protobuf.Codegen.sanitizeFieldName field.name
    optional := field.hasPresence && field.oneof.isNone && !requiredScalar, oneof := field.oneof
    implicitPresence := !field.hasPresence, protobuf := true }

/-- Field selection uses the base generator's names, including reserved fields
and real oneof members. The input namespace for RPC policies is synthetic. -/
public def Catalog.context (cat : Catalog) (root : CEL.Ty) (request : Option String := none) :
    CEL.Context :=
  { root, closed := true, qualifiedOnly := request.isSome
    field := fun parent key => do
      if parent == "$policy" then
        let some input := request | throw "missing RPC input"
        match key with
        | "principal" => return { name := key, ty := .nominal "pb64.authz.v1.Principal" }
        | "request" => return { name := key, ty := .nominal input }
        | _ => throw s!"unknown policy field {key}"
      let m ← cat.message parent
      let some f := m.field? key | throw s!"unknown field {parent}.{key}"
      return projection (← cat.schemaField m f default) m }

end Protovalidate.Codegen
