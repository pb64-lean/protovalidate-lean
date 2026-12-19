module

public import Protovalidate.Codegen.Fields
public import Protovalidate.Schema.Program
import Protovalidate.Cel.Regex

/-! Decode the source schema independently of any emitted predicates. Keep
the original protobuf scalar kind in the diagnostic even after promotion. -/

namespace Protovalidate.Codegen
open Schema

public structure StandardPlan where
  source : Standard
  family : String

/-- Obtain the same ordered keys as the checker without running any test. -/
public def StandardPlan.ids (r : StandardPlan) : List RuleId :=
  r.source.ids r.family

namespace OptionValue

private abbrev Reader (α : Type) := OptionValue → Except String α

private def read (v : OptionValue) (name : String) (f : Reader α) :=
  (v.get? name).mapM f

private def many (v : OptionValue) (name : String) (f : Reader α) :=
  (v.all name).toList.mapM f

private def int : Reader Int
  | .signed i => pure i
  | _ => throw "expected signed integer"

private def nat : Reader Nat
  | .unsigned n => pure n
  | _ => throw "expected unsigned integer"

private def bits : Reader UInt64
  | .float b => pure (Float32.ofBits b).toFloat.toBits
  | .double b => pure b
  | _ => throw "expected IEEE-754 value"

private def time (v : OptionValue) : Except String Int := do
  let sec := (← v.read "seconds" int).getD 0
  let ns := (← v.read "nanos" int).getD 0
  return sec * 1000000000 + ns

private def str : Reader String
  | .text s => pure s
  | _ => throw "expected string"

private def data : Reader (List UInt8)
  | .bytes b => pure b.data.toList
  | _ => throw "expected bytes"

private def length (v : OptionValue) (key lower upper : String) : Except String LengthRules := do
  let len : LengthRules := ⟨← v.read key nat, ← v.read lower nat, ← v.read upper nat⟩
  if [len.exact,len.minimum,len.maximum].any (·.any (· ≥ 2^63)) then
    throw "length outside the CEL signed integer domain"
  return len

private def ordered (v : OptionValue) (kind : String) (readValue : Reader α)
    (mk : NumericRules α → Standard) : Except String StandardPlan := do
  let gt := if v.has "gte" then "gte" else "gt"
  let lt := if v.has "lte" then "lte" else "lt"
  let lo ← v.read gt readValue
  let hi ← v.read lt readValue
  let source := mk {
    constant := ← v.read "const" readValue
    lower := lo.map (⟨·, gt == "gte"⟩)
    upper := hi.map (⟨·, lt == "lte"⟩)
    inside := ← v.many "in" readValue
    outside := ← v.many "not_in" readValue }
  return ⟨source, kind⟩

private def strings (v : OptionValue) : Except String StandardPlan := do
  for k in ["ulid","protobuf_fqn","protobuf_dot_fqn","well_known_regex"] do
    if v.has k then throw s!"unsupported string format {k}"
  let fmt := Program.formats.find? (fun (k,_) => v.flag k)
  let pat ← v.read "pattern" str
  if let some p := pat then
    unless Cel.Regex.accepts p do throw s!"unsupported string.pattern {p}"
  let rules : StringRules := {
    constant := ← v.read "const" str
    characters := ← v.length "len" "min_len" "max_len"
    bytes := ← v.length "len_bytes" "min_bytes" "max_bytes"
    pattern := pat
    startsWith := ← v.read "prefix" str
    endsWith := ← v.read "suffix" str
    contains := ← v.read "contains" str
    notContains := ← v.read "not_contains" str
    inside := ← v.many "in" str
    outside := ← v.many "not_in" str
    format := fmt.map Prod.snd }
  return ⟨.string rules, "string"⟩

private def binary (v : OptionValue) : Except String StandardPlan := do
  for k in ["pattern","ip","ipv4","ipv6","uuid"] do
    if v.has k then throw s!"unsupported bytes.{k}"
  let rules : BytesRules := {
    constant := ← v.read "const" data
    length := ← v.length "len" "min_len" "max_len"
    startsWith := ← v.read "prefix" data
    endsWith := ← v.read "suffix" data
    contains := ← v.read "contains" data
    inside := ← v.many "in" data
    outside := ← v.many "not_in" data }
  return ⟨.bytes rules, "bytes"⟩

private def decode (v : OptionValue) (cat : Catalog) (k : String) (ty : CEL.Ty) :
    Except String StandardPlan := do
  match k,ty with
  | "string",.string => v.strings
  | "bytes",.bytes => v.binary
  | "bool",.bool =>
    return ⟨.boolean ((v.get? "const").map (fun _ => v.flag "const")), k⟩
  | "enum",.enum name =>
    let some e := cat.enums[name]? | throw s!"unknown enum {name}"
    let rules : EnumRules := {
      constant := ← v.read "const" int
      definedOnly := v.flag "defined_only"
      declaredNumbers := ← e.value.toList.mapM fun c => do
        let some n := c.number | throw s!"unnumbered {name} enum value"
        return n.toInt
      inside := ← v.many "in" int
      outside := ← v.many "not_in" int }
    return ⟨.enumeration rules, k⟩
  | "int32",.i32 | "sint32",.i32 | "sfixed32",.i32
  | "int64",.i64 | "sint64",.i64 | "sfixed64",.i64 => v.ordered k int .signed
  | "uint32",.u32 | "fixed32",.u32 | "uint64",.u64 | "fixed64",.u64 =>
    v.ordered k nat .unsigned
  | "float",.f32 | "double",.f64 =>
    v.ordered k bits (.double · (v.flag "finite"))
  | "duration",.duration => v.ordered k time .duration
  | "timestamp",.timestamp =>
    if v.flag "lt_now" || v.flag "gt_now" || v.has "within" then
      throw "timestamp rules require an explicit evaluation clock"
    v.ordered k time .timestamp
  | "repeated",.seq t _ =>
    if v.flag "unique" && (t matches .msg .. | .timestamp | .duration) then
      throw "repeated.unique requires scalar or enum elements"
    let len ← v.length "" "min_items" "max_items"
    return ⟨.repeated len (v.flag "unique"), k⟩
  | "map",.map .. =>
    return ⟨.map (← v.length "" "min_pairs" "max_pairs"),k⟩
  | _,_ => throw s!"unsupported standard rule {k} for {ty}"

public def standard (opts : OptionValue) (cat : Catalog) (ty : CEL.Ty) :
    Except String (Option StandardPlan) := do
  let mut found := none
  for (k,v) in opts.entries do
    unless ["ignore","required","cel","cel_expression"].contains k do
      if found.isSome then throw "multiple standard rule families"
      found := some (← v.decode cat k ty)
  return found

end OptionValue
end Protovalidate.Codegen
