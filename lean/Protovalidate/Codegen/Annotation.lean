module

public import Protovalidate.Codegen.Contract

/-! Lean literals for original annotations. In particular, quote numeric
annotations at the source model's exact precision before printing any
native tests. -/

namespace Protovalidate.Codegen.Emit
open CEL Schema

private def opt (p : α → String) : Option α → String
  | none => "none"
  | some a => "some " ++ protect (p a)

private def list (p : α → String) (xs : List α) := array (xs.map p)

private def length (r : LengthRules) :=
  tuple [opt toString r.exact,opt toString r.minimum,opt toString r.maximum]

private def ordered (p : α → String) (r : NumericRules α) :=
  let bound := fun (b : NumericBound α) => tuple [p b.value,toString b.inclusive]
  tuple [opt p r.constant,opt bound r.lower,opt bound r.upper,list p r.inside,list p r.outside]

private def bytes (v : List UInt8) := bytesText v ++ ".toList"

private def literal : Standard → String
  | .signed r => ".signed " ++ ordered toString r
  | .unsigned r => ".unsigned " ++ ordered toString r
  | .timestamp r => ".timestamp " ++ ordered toString r
  | .duration r => ".duration " ++ ordered toString r
  | .double r f => s!".double {ordered (fun v => "0x" ++ hex v.toNat 16) r} {f}"
  | .boolean v => ".boolean " ++ protect (opt toString v)
  | .repeated r u => s!".repeated {length r} {u}"
  | .map r => ".map " ++ length r
  | .enumeration r => ".enumeration " ++ tuple [opt toString r.constant,toString r.definedOnly,
      toString r.declaredNumbers,toString r.inside,toString r.outside]
  | .string r => ".string " ++ tuple [opt quote r.constant,length r.characters,length r.bytes,
      opt quote r.pattern,opt quote r.startsWith,opt quote r.endsWith,opt quote r.contains,
      opt quote r.notContains,list quote r.inside,list quote r.outside,opt reprStr r.format]
  | .bytes r => ".bytes " ++ tuple [opt bytes r.constant,length r.length,
      opt bytes r.startsWith,opt bytes r.endsWith,opt bytes r.contains,
      list bytes r.inside,list bytes r.outside]

private def subject : Ty → String
  | .i32 | .i64 => "x.toInt"
  | .enum _ => "x.toInt32.toInt"
  | .u32 | .u64 => "x.toNat"
  | .timestamp | .duration => "x.toTotalNanos"
  | .f64 => "x.toBits"
  | .f32 => "x.toFloat.toBits"
  | .bytes => "x.toList"
  | .seq .. => "x.toList.map Cel.Source.reflect"
  | .map .. => "x.toList.map fun e => (Cel.Source.reflect e.1, Cel.Source.reflect e.2)"
  | _ => "x"

private def standard (g : File) (name : String) (t : Ty) (s : StandardPlan) : Gen Unit := do
  let c := standardContract t (some s)
  let mode := if c.recognizers then "formats" else if !c.classes.isEmpty then "ieee" else "plain"
  let tests ← standardRules g.cat t "x" s
  let bounds := match s.source with
    | .double {lower := some l, upper := some u, ..} _ =>
      let o := (Primitives.ofCel default).doubleOrder
      s!" [{l.value}, {u.value}, {o.lessEqual l.value u.value}, {o.less u.value l.value}]"
    | _ => " []"
  line s!"pv_standard {name} (x : {leanType t}) {mode}{bounds} ({literal s.source})"
  line s!"  ({subject t}) ({conj (tests.map (·.prop))})"

private def short (s : String) :=
  "." ++ ((s.dropPrefix "Protovalidate.Schema.Kind.").dropPrefix "Protovalidate.Schema.Ignore.").toString

public def ignoreLit (i : Ignore) := short (reprStr i)

public def descriptor (f : Schema.Field) :=
  let card := match f.cardinality with
    | .singular => ".singular"
    | .repeated => ".repeated"
    | .map k v => s!".map ({short (reprStr k)}) ({short (reprStr v)})"
  tuple [toString f.number, quote f.name, short (reprStr f.kind),card,
    toString f.hasPresence, opt quote f.oneof, toString f.required,
    ignoreLit f.ignore, toString f.ignoreSpecified]

public def annotations (g : File) (p : MessagePlan) : Gen Unit := do
  let n := g.observation p.info.name
  for f in p.fields do
    let num := f.source.number
    let name := s!"{n}.schemaStandard{num}"
    let t := (projection f.source).ty
    line s!"@[expose] meta def {n}.schemaField{num} : Protovalidate.Schema.Field := {descriptor f.source}"
    if let some s := f.checks.standard then standard g name t s
    else line s!"@[expose] meta def {name} : Option Protovalidate.Schema.Standard := none"
    for (k,c) in f.items do
      if let some s := c.standard then standard g (name ++ "_" ++ itemKey k) (itemTy t k) s

end Protovalidate.Codegen.Emit
