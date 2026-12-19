module

public import Protovalidate.Codegen.Descriptor

/-!
Read annotation messages from their request descriptors. The record stream is
significant: repeated values append, scalar presence survives false and zero,
and another occurrence of a singular submessage merges into its predecessor.
-/

namespace Protovalidate.Codegen
open google.protobuf Protobuf.Encoding

public inductive OptionValue where
  | object (type : String) (fields : Array (String × OptionValue))
  | bool (b : Bool) | signed (i : Int) | unsigned (n : Nat) | enum (i : Int32)
  | float (bits : UInt32) | double (bits : UInt64)
  | text (s : String) | bytes (b : ByteArray)
  deriving Inhabited

namespace OptionValue

public def entries : OptionValue → Array (String × OptionValue)
  | .object _ fields => fields
  | _ => #[]

public def all (v : OptionValue) (name : String) :=
  v.entries.filterMap fun (k,x) => if k == name then some x else none

public def get? (v : OptionValue) (name : String) :=
  (v.entries.find? (·.1 == name)).map Prod.snd

public def has (v : OptionValue) (name : String) := (v.get? name).isSome

public def flag (v : OptionValue) (name : String) :=
  v.get? name matches some (.bool true)

public def string (v : OptionValue) (name : String) : String :=
  match v.get? name with
  | some (.text s) => s
  | _ => ""

public def ignore (v : OptionValue) : Int32 :=
  match v.get? "ignore" with
  | some (.enum i) => i
  | _ => 0

end OptionValue

private def wire (v : Except ProtoError α) : Except String α := v.mapError toString

private def messageValue (r : Record) : Except String Message := do
  unless r.value.isLEN do throw "expected length-delimited option message"
  let some msg ← wire (Message.mk #[r] |>.getMessage? r.fieldNum) | throw "missing option payload"
  return msg

private def scalar (cat : Catalog) (fd : FieldDescriptorProto) (r : Record) :
    Except String (Array OptionValue) := do
  let m := Message.mk #[r]
  let n := r.fieldNum
  let some ty := fd.type | throw "option has no field type"
  if r.value.isLEN && fd.label != some .LABEL_REPEATED && ty != .TYPE_STRING && ty != .TYPE_BYTES then
    throw "packed occurrence of singular option"
  match ty with
  | .TYPE_BOOL => return (← wire (m.getRepeatedBool n)).map .bool
  | .TYPE_STRING => return (← wire (m.getExpandedString n)).map .text
  | .TYPE_BYTES => return (← wire (m.getExpandedBytes n)).map .bytes
  | .TYPE_INT32 => return (← wire (m.getRepeatedVarint_int32 n)).map (.signed ·.toInt)
  | .TYPE_SINT32 => return (← wire (m.getRepeatedVarint_sint32 n)).map (.signed ·.toInt)
  | .TYPE_SFIXED32 => return (← wire (m.getRepeatedI32_sfixed32 n)).map (.signed ·.toInt)
  | .TYPE_INT64 => return (← wire (m.getRepeatedVarint_int64 n)).map (.signed ·.toInt)
  | .TYPE_SINT64 => return (← wire (m.getRepeatedVarint_sint64 n)).map (.signed ·.toInt)
  | .TYPE_SFIXED64 => return (← wire (m.getRepeatedI64_sfixed64 n)).map (.signed ·.toInt)
  | .TYPE_UINT32 => return (← wire (m.getRepeatedVarint_uint32 n)).map (.unsigned ·.toNat)
  | .TYPE_FIXED32 => return (← wire (m.getRepeatedI32_fixed32 n)).map (.unsigned ·.toNat)
  | .TYPE_UINT64 => return (← wire (m.getRepeatedVarint_uint64 n)).map (.unsigned ·.toNat)
  | .TYPE_FIXED64 => return (← wire (m.getRepeatedI64_fixed64 n)).map (.unsigned ·.toNat)
  | .TYPE_FLOAT => return (← wire (m.getRepeatedI32_fixed32 n)).map .float
  | .TYPE_DOUBLE => return (← wire (m.getRepeatedI64_fixed64 n)).map .double
  | .TYPE_ENUM =>
    let name := fullName (fd.type_name.getD "")
    let some e := cat.enums[name]? | throw s!"unresolved enum {name}"
    let xs ← wire (m.getRepeatedVarint_int32 n)
    for i in xs do
      unless e.value.any (·.number == some i) do throw s!"unknown {name} value {i}"
    return xs.map .enum
  | _ => throw "unsupported option type"

/-- Decode every populated branch before applying ignore policies. This also
rejects unknown wire fields and populated user-defined extensions inside
item, key, value and custom rules. -/
private def decodeFields (cat : Catalog) : Nat → String → Message → OptionValue →
    Except String OptionValue
  | 0, _, _, _ => throw "option recursion limit exceeded"
  | fuel+1, name, msg, prior => do
    let m ← cat.message name
    let mut values := prior.entries
    for r in msg.records do
      let some f := m.desc.field.find? (fun f => f.number.map (·.toUInt32.toNat) == some r.fieldNum)
        | if let some (ext,_) := cat.extensions[(name,r.fieldNum)]? then
            throw s!"unsupported predefined rule extension {ext} on {name}"
          else throw s!"unknown rule fields at {name}#{r.fieldNum}"
      let some key := f.name | throw s!"unnamed rule field on {name}"
      let many := f.label == some .LABEL_REPEATED
      let mut prev := none
      unless many do
        prev := values.find? (·.1 == key)
        values := values.filter fun (k,_) =>
          k != key && (f.oneof_index.isNone || (m.field? k).bind (·.oneof_index) != f.oneof_index)
      if f.type == some .TYPE_MESSAGE then
        let child := fullName (f.type_name.getD "")
        let v ← (decodeFields cat fuel child (← messageValue r)
          (prev.map Prod.snd |>.getD default)).mapError (s!"{name}.{key}: " ++ ·)
        values := values.push (key,v)
      else
        let xs ← (scalar cat f r).mapError (s!"{name}.{key}: " ++ ·)
        values := values ++ xs.map (key,·)
    return .object name values

/-- Distinguish the three unrelated uses of tag 1159 by extendee. -/
public inductive Annotation where
  | field | message | oneof | method | predefined

private def Annotation.identity : Annotation → String × Nat × String × String
  | .field => ("FieldOptions",1159,"buf.validate.field","buf.validate.FieldRules")
  | .message => ("MessageOptions",1159,"buf.validate.message","buf.validate.MessageRules")
  | .oneof => ("OneofOptions",1159,"buf.validate.oneof","buf.validate.OneofRules")
  | .method => ("MethodOptions",51000,"pb64.authz.v1.method","pb64.authz.v1.MethodAuthorization")
  | .predefined => ("FieldOptions",1160,"buf.validate.predefined","buf.validate.PredefinedRules")

public def Catalog.annotation (cat : Catalog) (kind : Annotation)
    (unknown : Generated.UnknownFields) : Except String (Option OptionValue) := do
  let (opts,number,ext,name) := kind.identity
  let some chunks := unknown[number]? | return none
  let some (actual,f) := cat.extensions[("google.protobuf." ++ opts,number)]?
    | throw s!"missing extension declaration for {ext}"
  unless actual == ext && f.type == some .TYPE_MESSAGE && f.label == some .LABEL_OPTIONAL &&
      f.type_name == some ("." ++ name) do
    throw s!"invalid extension declaration for {ext}"
  let mut merged := Message.mk #[]
  for chunk in chunks do
    merged := merged.combine (← messageValue ⟨number,chunk⟩)
  return some (← decodeFields cat 10000 name merged default)

/-- Check tag 1160 before pruning ignored fields or following validation
dependencies. Only the built-in rules in validate.proto define predicates. -/
public def Catalog.checkPredefined (cat : Catalog) : Except String Unit := do
  let check (name : String) (f : FieldDescriptorProto) (builtin : Bool) := do
    let some opts := f.options | return
    let some rules ← (cat.annotation .predefined opts.«Unknown.Fields»).mapError
      (s!"{name}: buf.validate.predefined: " ++ ·) | return
    unless builtin || rules.entries.isEmpty do
      throw s!"{name}: unsupported predefined rule extension buf.validate.predefined"
  let library := cat.messages["buf.validate.PredefinedRules"]?
  for (name,m) in cat.messages do
    let builtin := library.any (·.file == m.file) && name.startsWith "buf.validate."
    for f in m.desc.field do
      check (qualify name (f.name.getD "?")) f builtin
  for (_,(name,f)) in cat.extensions do check name f false

end Protovalidate.Codegen
