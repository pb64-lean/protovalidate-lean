module

public import Protovalidate.Codegen.Views

namespace Protovalidate.Codegen.Emit
open CEL

private def oneof (l : Layout) (s : Slot) : Gen Unit := do
  let n := l.name ++ "." ++ s.sumName
  if s.checked then
    line s!"inductive {n} where"
    for a in s.arms do line s!"  | {a.name} : {a.type} → {n}"
    line s!"\n@[expose] def {n}.ValidPred : {s.base} → Prop"
    for a in s.arms do
      let prop := (a.nested.map (· ++ ".ValidPred x")).getD a.pred.prop
      line s!"  | .{a.base} x => {prop}"
    line s!"\ndef {n}.checkPred : (b : {s.base}) → Protovalidate.Decision ({n}.ValidPred b)"
    for a in s.arms do
      let check := match a.nested with
        | some m => m ++ ".checkPred x"
        | none => if a.pred.rules.isEmpty then ".ok trivial" else a.pred.check a.field.source.name
      line s!"  | .{a.base} x => {check}"
    line s!"\n@[expose] def {n}.ofPred : (b : {s.base}) → {n}.ValidPred b → {n}"
    for a in s.arms do
      let x := match a.nested with
        | some m => s!"({m}.ofPred x h)"
        | none => if a.pred.rules.isEmpty then "x" else "⟨x,h⟩"
      line s!"  | .{a.base} x, h => .{a.name} {x}"
    line s!"\n@[expose] def {n}.toBase : {n} → {s.base}"
    for a in s.arms do line s!"  | .{a.name} x => .{a.base} {a.erase "x"}"
    line s!"\nderive_validator {n} for {s.base}\n"
  let input := if s.required then s.sum else s!"Option {s.sum}"
  for a in s.arms do
    let pat := "." ++ a.name ++ " v"
    line s!"def {s.sum}.{a.accessor} : {input} → {leanType a.ty}"
    line s!"  | {if s.required then pat else "some " ++ protect pat} => {a.erase "v"}"
    if !s.required || s.arms.length > 1 then line s!"  | _ => {fallback (projection a.field.source)}"
    line

private def presence (s : Slot) (x : String) : Fact :=
  let message := if s.group then s!"exactly one field of oneof {s.key} must be set" else "value is required"
  let err := violation (quote s.key) "\"required\"" (quote message)
  ⟨s.present, x ++ ".isSome", s!"(.test {x}.isSome {err})"⟩

public def fieldFacts (g : File) (l : Layout) (s : Slot) : Except String (List Fact) := do
  let x := s.input l.binder
  let mut facts := if s.unwrapped then [presence s x] else []
  if !s.checked then return facts
  if s.optional then
    let (pred,check) := match s.nested with
      | some n => (n ++ ".ValidPred x",n ++ ".checkPred")
      | none => (s.pred.prop,s!"(fun (x : {s.base}) => {s.pred.check s.key})")
    let prop := s!"∀ x, {x} = some x → ({pred})"
    return facts ++ [⟨s.name,prop,s!"(Protovalidate.Decision.optional {check} {x})"⟩]
  if let some n := s.nested then
    facts := facts ++ [⟨s.elements,s!"∀ x ∈ {x}, {n}.ValidPred x",s!"(Protovalidate.checkArray {n}.checkPred {x})"⟩]
  if s.constrained then
    let some f := s.fields.head? | throw s!"missing field {s.key}"
    let p ← fieldRules g f (s.rebuilt l.binder "")
    facts := facts ++ [⟨s.name,p.prop,p.check s.key⟩]
  return facts

public def view (f : FieldPlan) (x : String) (owner : MessageInfo) :=
  protobufView (projection f.source owner) x

private def selection (sel : Selection) (views : Views) :
    Except String Rule := do
  let ps ← sel.fields.mapM fun name => do
    let some v := views.lookup name | throw s!"missing field {name} in message oneof"
    return v.present
  let mut clauses := []
  for a in ps, i in [:ps.length] do
    for b in ps.drop (i+1) do clauses := clauses ++ [s!"¬({a} ∧ {b})"]
  if sel.required then clauses := clauses ++ [" ∨ ".intercalate ps]
  return ⟨"message.oneof","message oneof presence constraint",conj clauses,none⟩

public def messageFacts (l : Layout) (subject : Slot → String)
    (native : Views := []) : Except String (List Fact) := do
  let views := l.slots.flatMap fun s => s.fields.map fun f => (f.source.name,view f (subject s) l.plan.info)
  let base := record (l.slots.map fun s => s.baseName ++ " := " ++ subject s)
  let x := s!"({base} : {l.base})"
  let cs ← l.plan.custom.toList.mapM (customRule · x (l.binder :: l.names ++ l.fields) (native ++ views))
  let selections ← l.plan.selections.toList.mapM (selection · views)
  return l.rules.zipWith (fun n r => ⟨n,r.prop,s!"(.test ({r.prop}) {r.error ""})"⟩) (cs ++ selections)

public def validator (g : File) (l : Layout) : Gen Unit := do
  let n := l.name
  let b := l.binder
  for s in l.slots do
    if s.group then oneof l s
    if !s.getter.isEmpty then
      let some f := s.fields.head? | throw s!"missing field {s.key}"
      line s!"def {n}.{s.getter} ({s.name} : {s.type}) : {s.base} :="
      line s!"  {(s.erase s.name)}.getD {fallback (projection f.source)}\n"
  let groups := l.slots.mapM (fieldFacts g l)
  let checks := (← groups).flatten
  let facts := checks ++ (← messageFacts l (·.rebuilt b "") (Access.views l (·.assemble b "")))
  line s!"structure {n}.ValidPred ({b} : {l.base}) : Prop where"
  for f in facts do line s!"  {f.name} : {f.prop}"
  line s!"\nstructure {n} where"
  for s in l.slots do line s!"  {s.name} : {s.type}"
  for f in ← messageFacts l (fun s => s.erase s.name) (Access.views l Slot.name) do line s!"  {f.name} : {f.prop}"
  line s!"\ndef {n}.checkPred ({b} : {l.base}) : Protovalidate.Decision ({n}.ValidPred {b}) :="
  for f in facts do
    line s!"  Protovalidate.Decision.require (·.{f.name}) {f.check} fun {f.name} =>"
  let proofs := if facts.isEmpty then "{}" else tuple (facts.map (·.name))
  line s!"  .ok (by exact {proofs})"
  let data := l.slots.map (fun s => s.name ++ " := " ++ s.assemble b "h.")
  let proofs := l.rules.map (fun key => key ++ " := h." ++ key)
  line s!"\n@[expose] def {n}.ofPred ({b} : {l.base}) (h : {n}.ValidPred {b}) : {n} :="
  line ("  { " ++ ",\n    ".intercalate (data ++ proofs) ++ " }")
  line s!"\n@[expose] def {n}.toBase (v : {n}) : {l.base} :="
  line ("  { " ++ ",\n    ".intercalate (l.slots.map fun s => s.baseName ++ " := " ++ s.erase ("v." ++ s.name)) ++ " }")
  line s!"\nderive_validator {n} for {l.base} with_decoder\n"

end Protovalidate.Codegen.Emit
