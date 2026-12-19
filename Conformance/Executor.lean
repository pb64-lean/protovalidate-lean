import Protobuf.Encoding
import Protobuf.Google.descriptor
import SupportedCasesValid.bool

/-!
A deliberately small executor for the statically supported slice of the
protovalidate v1.2.2 conformance corpus.  The official runner speaks one
unframed protobuf request/response pair over stdin/stdout.  Keeping the
harness envelope decoder here (instead of translating the descriptor-heavy
harness proto) makes the dispatch table explicit and auditable.

This is not a dynamic protobuf implementation: every accepted `Any.type_url`
is listed in `runCase`, decoded as its generated Lean base type, and validated
by generated Lean code where the schema has an actual constraint.
-/

open Binary
open Protobuf Encoding
open google.protobuf (FileDescriptorSet FieldDescriptorProto)

namespace Conformance

private def decodeMessage (bytes : ByteArray) : Except String Message :=
  (protoDecodeParseResultExcept (Get.run (getThe Message) bytes).toExcept).mapError toString

private def encodeMessage (msg : Message) : ByteArray :=
  Put.run (put msg)

private def requiredString (msg : Message) (field : Nat) : Except String String := do
  let value ← (msg.getString? field).mapError toString
  match value with
  | some value => pure value
  | none => throw s!"missing string field {field}"

private def bytesOrEmpty (msg : Message) (field : Nat) : Except String ByteArray := do
  let value ← (msg.getBytes? field).mapError toString
  pure (value.getD ByteArray.empty)

private def requiredMessage (msg : Message) (field : Nat) : Except String Message := do
  let value ← (msg.getMessage? field).mapError toString
  match value with
  | some value => pure value
  | none => throw s!"missing message field {field}"

private def stringValue (value : String) : ProtoVal :=
  .LEN value.toUTF8

private def messageValue (msg : Message) : ProtoVal :=
  .LEN (encodeMessage msg)

private def record (fieldNum : Nat) (value : ProtoVal) : Record :=
  { fieldNum, value }

private def fieldPathElement (number : Nat) (name : String) (fieldType : Nat) : Message :=
  { records := #[
      record 1 (.VARINT number),
      record 2 (stringValue name),
      record 3 (.VARINT fieldType),
    ] }

/-- All message and rule types in the supported slice are top-level. Resolve
each component against the harness descriptors, following fully qualified
type names for message-valued fields. -/
private def descriptorField? (fdset : FileDescriptorSet) (typeName name : String) :
    Option FieldDescriptorProto :=
  fdset.file.findSome? fun file =>
    file.message_type.findSome? fun desc => do
      guard (typeName == s!".{← file.package}.{← desc.name}")
      desc.field.find? fun field => field.name == some name

private def fieldPath? (fdset : FileDescriptorSet) (root path : String) : Option Message := do
  let mut typeName := root
  let mut records := #[]
  for name in path.splitOn "." do
    let field ← descriptorField? fdset typeName name
    let number ← field.number
    let kind ← field.type
    guard (number > 0 && kind.toInt32 > 0)
    let element := fieldPathElement number.toInt.toNat name kind.toInt32.toInt.toNat
    records := records.push (record 1 (messageValue element))
    typeName := field.type_name.getD ""
  return { records }

private def compilationError (error : String) : Message :=
  { records := #[record 3 (stringValue error)] }

private def validationFailure (fdset : FileDescriptorSet) (typeUrl : String)
    (v : Protovalidate.Violation) : Message := Id.run do
  let typeName := "." ++ (typeUrl.dropPrefix "type.googleapis.com/").toString
  let some valueField := fieldPath? fdset typeName v.fieldPath
    | return compilationError s!"unknown violation field {typeName}.{v.fieldPath}"
  -- In this slice every standard rule ID is its dotted path in FieldRules.
  let some ruleField := fieldPath? fdset ".buf.validate.FieldRules" v.ruleId
    | return compilationError s!"unknown violation rule {v.ruleId}"
  let violation : Message := { records := #[
    record 5 (messageValue valueField),
    record 6 (messageValue ruleField),
    record 2 (stringValue v.ruleId),
    record 3 (stringValue v.message),
  ] }
  -- TestResult.validation_error -> Violations.violations -> Violation.
  let violations : Message := { records := #[record 1 (messageValue violation)] }
  return { records := #[record 2 (messageValue violations)] }

-- The official failure vectors share a single field/rule pair. Exercise
-- different metadata and ensure unknown paths cannot reuse that pair.
#guard Id.run do
  let fdset : FileDescriptorSet := { file := #[{
    package := some "buf.validate"
    message_type := #[
      { name := some "Probe", field := #[
          { name := some "title", number := some 7, type := some .TYPE_STRING }] },
      { name := some "FieldRules", field := #[
          { name := some "required", number := some 25, type := some .TYPE_BOOL }] }
    ] }] }
  let encode := validationFailure fdset "type.googleapis.com/buf.validate.Probe"
  let v : Protovalidate.Violation := { fieldPath := "title", ruleId := "required", message := "missing" }
  let .ok errors := requiredMessage (encode v) 2 | return false
  let .ok violation := requiredMessage errors 1 | return false
  let .ok field := requiredMessage violation 5 | return false
  let .ok rule := requiredMessage violation 6 | return false
  return (requiredString violation 2).toOption == some v.ruleId &&
    (requiredString violation 3).toOption == some v.message &&
    (bytesOrEmpty field 1).toOption == some (encodeMessage (fieldPathElement 7 "title" 9)) &&
    (bytesOrEmpty rule 1).toOption == some (encodeMessage (fieldPathElement 25 "required" 8)) &&
    ((encode { v with fieldPath := "unknown" }).getLastValueOf? 3).isSome &&
    ((encode { v with ruleId := "unknown" }).getLastValueOf? 3).isSome

private def success : Message :=
  { records := #[record 1 (.VARINT 1)] }

private def decodeError (typeName error : String) : Message :=
  compilationError s!"{typeName}: generated Lean decoder rejected the case: {error}"

private def runCase (fdset : FileDescriptorSet) (typeUrl : String) (bytes : ByteArray) : Message :=
  match typeUrl with
  | "type.googleapis.com/buf.validate.conformance.cases.BoolNone" =>
      match buf.validate.conformance.cases.BoolNone.decode bytes with
      | .ok _ => success
      | .error error => decodeError "BoolNone" (toString error)
  | "type.googleapis.com/buf.validate.conformance.cases.BoolExample" =>
      match buf.validate.conformance.cases.BoolExample.decode bytes with
      | .ok _ => success
      | .error error => decodeError "BoolExample" (toString error)
  | "type.googleapis.com/buf.validate.conformance.cases.BoolConstTrue" =>
      match buf.validate.conformance.cases.BoolConstTrue.decode bytes with
      | .error error => decodeError "BoolConstTrue" (toString error)
      | .ok base =>
          match buf.validate.conformance.cases.Valid.BoolConstTrue.validate base with
          | .ok _ => success
          | .error violation => validationFailure fdset typeUrl violation
  | "type.googleapis.com/buf.validate.conformance.cases.BoolConstFalse" =>
      match buf.validate.conformance.cases.BoolConstFalse.decode bytes with
      | .error error => decodeError "BoolConstFalse" (toString error)
      | .ok base =>
          match buf.validate.conformance.cases.Valid.BoolConstFalse.validate base with
          | .ok _ => success
          | .error violation => validationFailure fdset typeUrl violation
  | unsupported =>
      compilationError s!"unsupported static conformance type: {unsupported}"

private def runEntry (fdset : FileDescriptorSet) (entryBytes : ByteArray) : Except String Record := do
  let entry ← decodeMessage entryBytes
  let caseName ← requiredString entry 1
  let anyMessage ← requiredMessage entry 2
  let typeUrl ← requiredString anyMessage 1
  let value ← bytesOrEmpty anyMessage 2
  let result := runCase fdset typeUrl value
  let resultEntry : Message := { records := #[
    record 1 (stringValue caseName),
    record 2 (messageValue result),
  ] }
  pure (record 1 (messageValue resultEntry))

private def execute (input : ByteArray) : Except String ByteArray := do
  let request ← decodeMessage input
  let fdset ← (FileDescriptorSet.decode (← bytesOrEmpty request 2)).mapError toString
  let mut results := #[]
  for candidate in request.getValuesOf 3 do
    let .LEN entryBytes := candidate
      | throw "TestConformanceRequest.cases contained a non-message value"
    results := results.push (← runEntry fdset entryBytes.toByteArray)
  pure (encodeMessage { records := results })

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let input ← stdin.readBinToEnd
  match execute input with
  | .ok response =>
      stdout.write response
      stdout.flush
      pure 0
  | .error error =>
      stderr.putStrLn s!"protovalidate Lean conformance executor: {error}"
      pure 1

end Conformance

def main : IO UInt32 :=
  Conformance.main
