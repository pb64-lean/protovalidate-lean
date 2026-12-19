module

public import Protovalidate.Codegen.Model
import Protovalidate.Cel.Decimal

/-! Specialize an ordered standard program to native, readable Lean predicates.
The source certificate checks those predicates against the independent schema. -/

namespace Protovalidate.Codegen.Emit
open CEL Schema

public structure Rule where
  id : String
  message : String
  prop : String
  empty : Option (String × String) := none

public def Rule.error (r : Rule) (path : String) : String :=
  let normal := violation (quote path) (quote r.id) (quote r.message)
  match r.empty with
  | none => normal
  | some (test,id) =>
    let empty := violation (quote path) (quote id) "\"value is empty\""
    s!"(if {test} then {empty} else {normal})"

public structure Predicate where
  rules : List Rule
  skip : Option String := none

public def Predicate.prop (p : Predicate) : String :=
  let body := conj (p.rules.map (·.prop))
  match p.skip with
  | none => body
  | some z => s!"{z} ∨ ({body})"

public def Predicate.check (p : Predicate) (path : String) : String :=
  let body := p.rules.foldr (fun r tail =>
    let head := s!"(.test ({r.prop}) {r.error path})"
    if tail.isEmpty then head else s!"(.both {head} fun _ => {tail})") ""
  match p.skip with
  | none => body
  | some z => s!"(.unlessZero ({z}) fun _ => {body})"

private def arg (i : Int) := if i < 0 then protect (toString i) else toString i

private def time (t : Ty) (i : Int) : String :=
  let s := if t == .duration then i.tdiv 1000000000 else i / 1000000000
  s!"{t}.mk {arg s} {arg (i - s * 1000000000)}"

private abbrev Atom := String × String

private def choices (t : Ty) (x : String) (inside outside : List α) (text : α → String) :
    List Atom := Id.run do
  let mut tests := []
  for (neg,vs) in [(false,inside),(true,outside)] do
    if vs.isEmpty then continue
    let vals := vs.map text
    let prop := match t with
      | .enum _ | .duration | .f32 | .f64 =>
        " ∨ ".intercalate <| vals.map fun v =>
          if t.wide == .f64 then s!"Cel.floatEq {x} {v}" else s!"{x} == {v}"
      | _ =>
        let vals := if t.integral then vals.map (fun v => s!"({v} : {t.wide})") else vals
        s!"Cel.containsBy {Term.equalFn t t.wide} {x} (Cel.toList #{array vals})"
    tests := tests ++ [if neg then (s!"¬({prop})","value must not be in the disallowed list")
                      else (prop,"value must be in the allowed list")]
  return tests

private def numeric (t : Ty) (x : String) (r : NumericRules α)
    (text label : α → String) (order : NumericOrder α) : List Atom := Id.run do
  let mut tests := r.constant.toList.map fun v =>
    let cmp := if t.wide == .f64 then s!"Cel.floatEq {x} {text v}"
      else if t.integral then s!"{x} = {text v}" else s!"{x} == {text v}"
    (cmp,"value must equal " ++ label v)
  let bound := fun (low : Bool) (b : NumericBound α) =>
    let op := if low then (if b.inclusive then "≥" else ">") else (if b.inclusive then "≤" else "<")
    let ascii := if t.integral then (op.replace "≥" ">=").replace "≤" "<=" else op
    (s!"{x} {op} {text b.value}",s!"{ascii} {label b.value}")
  let lo := r.lower.map (bound true)
  let hi := r.upper.map (bound false)
  match r.lower, r.upper, lo, hi with
  | some l, some h, some a, some b =>
    let inverted := order.less h.value l.value
    let prop := if inverted then s!"{b.1} ∨ {a.1}" else if order.lessEqual l.value h.value then
      s!"{a.1} ∧ {b.1}" else "False"
    let msg := if inverted then s!"{b.2} or {a.2}" else s!"{a.2} and {b.2}"
    tests := tests ++ [(prop,"value must be " ++ msg)]
  | _,_,_,_ =>
    for (prop,msg) in lo.toList ++ hi.toList do
      tests := tests ++ [(prop,"value must be " ++ msg)]
  return tests ++ choices t x r.inside r.outside text

private def lengths (x : String) (r : LengthRules) (unit : String) : List Atom := Id.run do
  let start := match unit with
    | "items" => "list must have " | "entries" => "map must have " | _ => "value length must be "
  let mut out := []
  let h := fresh (identifiers x) "h"
  for (m,op,label) in [(r.exact,"=",""), (r.minimum,"≥","at least "), (r.maximum,"≤","at most ")] do
    if let some n := m then
      let p := s!"if {h} : {x}.size < 9223372036854775808 then {x}.size {op} {n} else False"
      out := out ++ [(protect p,s!"{start}{label}{n} {unit}")]
  return out

private def format (x : String) (f : TextFormat) : Atom :=
  let (prop,what) := match f with
    | .email => (x ++ ".isEmail","email address")
    | .hostname => (x ++ ".isHostname","hostname")
    | .ip => (x ++ ".isIp","IP address")
    | .ipv4 => (x ++ ".isIp 4","IPv4 address")
    | .ipv6 => (x ++ ".isIp 6","IPv6 address")
    | .uri => (x ++ ".isUri","URI")
    | .uriReference => (x ++ ".isUriRef","URI reference")
    | .address => (s!"{x}.isHostname ∨ {x}.isIp","hostname or IP address")
    | .uuid => ("Cel.regexMatch " ++ x ++ " \"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$\"","UUID")
    | .trimmedUuid => ("Cel.regexMatch " ++ x ++ " \"^[0-9a-fA-F]{32}$\"","trimmed UUID")
    | .ipWithPrefix => (x ++ ".isIpPrefix","IP with prefix length")
    | .ipv4WithPrefix => (x ++ ".isIpPrefix 4","IPv4 with prefix length")
    | .ipv6WithPrefix => (x ++ ".isIpPrefix 6","IPv6 with prefix length")
    | .ipPrefix => (x ++ ".isIpPrefix 0 true","IP prefix")
    | .ipv4Prefix => (x ++ ".isIpPrefix 4 true","IPv4 prefix")
    | .ipv6Prefix => (x ++ ".isIpPrefix 6 true","IPv6 prefix")
    | .hostAndPort => (x ++ ".isHostAndPort true","host and port")
  (prop,"value must be a valid " ++ what)

private def stringTests (x : String) (r : StringRules) : List Atom :=
  r.constant.toList.map (fun v => (s!"{x} = {quote v}","value must equal " ++ quoteCEL v)) ++
  lengths x r.characters "characters" ++ lengths (x ++ ".toUTF8") r.bytes "bytes" ++
  r.pattern.toList.map (fun v => (s!"Cel.regexMatch {x} {quote v}","value must match pattern " ++ quoteCEL v)) ++
  r.startsWith.toList.map (fun v => (s!"{x}.startsWith {quote v}","value must start with " ++ quoteCEL v)) ++
  r.endsWith.toList.map (fun v => (s!"{x}.endsWith {quote v}","value must end with " ++ quoteCEL v)) ++
  r.contains.toList.map (fun v => (s!"Cel.contains {x} {quote v}","value must contain " ++ quoteCEL v)) ++
  r.notContains.toList.map (fun v => (s!"¬Cel.contains {x} {quote v}","value must not contain " ++ quoteCEL v)) ++
  choices .string x r.inside r.outside quote ++ r.format.toList.map (format x)

private def byteTests (x : String) (r : BytesRules) : List Atom :=
  r.constant.toList.map (fun v => (s!"{x} = {bytesText v}","value must equal the expected bytes")) ++
  lengths x r.length "bytes" ++
  r.startsWith.toList.map (fun v => (s!"{x}.startsWith {bytesText v}","value must start with the expected bytes")) ++
  r.endsWith.toList.map (fun v => (s!"{x}.endsWith {bytesText v}","value must end with the expected bytes")) ++
  r.contains.toList.map (fun v => (s!"Cel.contains {x} {bytesText v}","value must contain the expected bytes")) ++
  choices .bytes x r.inside r.outside bytesText

private def enumLabel (cat : Catalog) (t : Ty) (v : Int) : String := Id.run do
  if let some desc := cat.enums[t.label]? then
    if let some c := desc.value.find? (fun c => c.number.map Int32.toInt == some v) then
      return "." ++ ident (c.name.getD "")
  return ".«Unknown.Value» " ++ arg v

private def tests (cat : Catalog) (t : Ty) (x : String) : Standard → List Atom
  | .signed r => numeric t x r toString toString .int
  | .unsigned r => numeric t x r toString (fun n => s!"{n}u") .nat
  | .duration r | .timestamp r => numeric t x r (fun i => protect (time t i)) (time t) .int
  | .double r finite =>
    let subject := if t == .f32 then x ++ ".toFloat" else x
    let label := fun b => if t == .f32 then Cel.Decimal.formatBits32 (Float.ofBits b).toFloat32.toBits
      else Cel.Decimal.formatBits b
    numeric t subject r floatText label (Primitives.ofCel default).doubleOrder ++
      (if finite then [(s!"¬{subject}.isNaN ∧ ¬{subject}.isInf","value must be finite")] else [])
  | .boolean c => c.toList.map (fun b => (s!"{x} = {b}",s!"value must be {b}"))
  | .string r => stringTests x r
  | .bytes r => byteTests x r
  | .enumeration r =>
    let y := x ++ ".toInt32"
    let eq := fun i => s!"{y} == {arg i}"
    r.constant.toList.map (fun v => (eq v,"value must equal " ++ enumLabel cat t v)) ++
      (if r.definedOnly then [(" ∨ ".intercalate (r.declaredNumbers.map eq),"value must be a defined enum value")] else []) ++
      choices t y r.inside r.outside arg
  | .repeated r unique =>
    let eq := Term.equalFn t.element t.element
    lengths x r "items" ++ (if unique then
      [(s!"Cel.uniqueBy {eq} (Cel.toList {x})","list items must be unique")] else [])
  | .map r => lengths x r "entries"

public def standardRules (cat : Catalog) (t : Ty) (x : String) (s : StandardPlan) :
    Except String (List Rule) := do
  let bodies := tests cat t x s.source
  let ids := s.ids
  unless ids.length == bodies.length do throw s!"inconsistent {s.family} program"
  return ids.zipWith (fun id (prop,msg) =>
    ⟨id.id,msg,prop,id.emptyId.map fun key => (x ++ ".isEmpty", key)⟩) bodies

public def zero (t : Ty) (x : String) (neg := false) : String :=
  let test := match t with
    | .string | .seq .. | .map .. => x ++ ".isEmpty"
    | .bytes => x ++ ".size = 0"
    | .enum _ => x ++ ".toInt32 = 0"
    | .bool => x ++ " = false"
    | .f32 => s!"Cel.floatEq {x}.toFloat (Float.ofBits 0)"
    | .f64 => s!"Cel.floatEq {x} (Float.ofBits 0)"
    | _ => x ++ " = 0"
  if !neg then test else match t with
    | .bool => x ++ " = true"
    | .f32 | .f64 => "¬" ++ protect test
    | .string | .seq .. | .map .. => "¬" ++ test
    | _ => test.replace " = 0" " ≠ 0"

public def customRule (c : Custom) (x : String) (reserved : List String := [])
    (views : Views := []) : Except String Rule := do
  let tr ← translate c.checked "x" "evaluationTimestamp" reserved views x
  return { id := c.id, message := if c.message.isEmpty then c.source.original else c.message
           prop := tr.predicate }

public def checks (cat : Catalog) (t : Ty) (x : String) (c : Checks) (implicit : Bool) :
    Except String Predicate := do
  if c.ignore == .always then return ⟨[],none⟩
  let mut rs := []
  if implicit && c.required then
    rs := [{id := "required",message := "value is required",prop := zero t x true}]
  if let some st := c.standard then rs := rs ++ (← standardRules cat t x st)
  let skip := if implicit && !c.required && c.ignore == .ifZeroValue then some (zero t x) else none
  return ⟨rs ++ (← c.custom.toList.mapM (customRule · x)),skip⟩

/-- The format-specific empty ID is for the first failure, including among
constraints on a single item. Zero-ignored items cannot trigger that ID. -/
private def quantified (key xs : String) (p : Predicate) : Rule := Id.run do
  let (id,noun) := match key with
    | "keys" => ("map.keys","key") | "values" => ("map.values","value")
    | _ => ("repeated.items","item")
  let names := if p.skip.isSome then ["ignore_zero"] else (p.rules.map (·.id)).mergeSort
  let message := s!"every {noun} must satisfy: {comma names}"
  let mut empty := none
  if p.skip.isNone then
    let before := p.rules.takeWhile (·.empty.isNone)
    if let some (_,e) := p.rules[before.length]?.bind (·.empty) then
      let prev := if before.isEmpty then "" else " && decide (" ++ conj (before.map (·.prop)) ++ ")"
      empty := some (s!"({xs}.find? (fun v => !decide ({p.prop}))).any (fun v => v.isEmpty{prev})",e)
  return ⟨id,message,s!"∀ v ∈ {xs}, {p.prop}",empty⟩

public def fieldRules (g : File) (f : FieldPlan) (x : String) : Except String Predicate := do
  let t := (projection f.source).ty
  let p ← checks g.cat t x f.checks (!f.source.hasPresence)
  -- Count the checks inside each quantifier, even though a group reports
  -- a single violation. Both the local layout and imported preflight use this.
  let mut count := p.rules.length
  let mut rs := []
  for (key,c) in f.items do
    if c.count == 0 then continue
    let sub := if key == "keys" then t.iterator else t.element
    let xs := if key == "items" then x else x ++ "." ++ key
    let item ← checks g.cat sub "v" {c with required := false} true
    count := count + item.rules.length
    rs := rs ++ [quantified key xs item]
  let split := p.rules.length - f.checks.custom.size
  let mut body := p.rules.take split ++ rs ++ p.rules.drop split
  -- Explicit presence and checkArray are emitted separately in Refine.fieldFacts.
  if f.source.hasPresence && f.source.oneof.isNone && f.checks.required && f.checks.ignore != .always then
    count := count + 1
  if let some child := g.child f then
    count := count + 1
    if t matches .map .. then
      body := body ++ [⟨"map.values.message","every map value must be valid",
        s!"∀ v ∈ {x}.values, {child}.ValidPred v",none⟩]
    else if f.source.hasPresence && !body.isEmpty then
      body := body ++ [⟨"message","embedded message must satisfy its rules",s!"{child}.ValidPred {x}",none⟩]
  (checkChain count).mapError (s!"field {f.source.name}: " ++ ·)
  return {p with rules := body}

end Protovalidate.Codegen.Emit
