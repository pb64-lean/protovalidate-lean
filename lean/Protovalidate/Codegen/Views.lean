module

public import Protovalidate.Codegen.Layout

/-! Public predicates can refer directly to a oneof accessor or descend
through an optional field. Prove each such view equal to its projection
on the erased record before using the ordinary CEL certificate. -/

namespace Protovalidate.Codegen.Emit
open CEL

public structure Access where
  key : String
  slot : Slot
  first : Field
  rest : List Field
  test : Bool

private def chain : Checked → Option (List (String × Field))
  | .node (.ident "this") .. => some []
  | .node (.call "dyn" none _) _ [x] .. => chain x
  | .node (.select _ key _) _ [x] (some f) .. => do
    guard f.protobuf
    return (← chain x) ++ [(key,f)]
  | _ => none

private def access? (l : Layout) (x : Checked) (test : Bool) : Option Access := do
  let path@((k,f)::tail) ← chain x | none
  let s ← l.slots.find? (·.fields.any (·.source.name == k))
  guard (s.group || (s.optional && !s.required && !tail.isEmpty))
  guard (test || !(x.ty matches .seq .. | .map ..))
  guard (!tail.isEmpty || x.ty != .f32)
  return ⟨".".intercalate (path.map Prod.fst),s,f,tail.map Prod.snd,test⟩

private def paths (l : Layout) (x : Checked) (test := false) : List Access :=
  if let some a := access? l x test then [a]
  else
    let .node original _ args .. := x
    -- Only a free `this` denotes the owner. A binder with that name
    -- shadows it in every body, but never in the collection itself.
    if binder? original == some "this" then
      match args with
      | receiver :: _ => paths l receiver
      | [] => []
    else args.flatMap fun y => paths l y (original matches .call "has" none _)
termination_by sizeOf x

public def Layout.accesses (l : Layout) := Id.run do
  let mut result : Array Access := #[]
  for c in l.plan.custom do
    for a in paths l c.checked do
      unless result.any (fun b => b.key == a.key && b.test == a.test) do
        result := result.push a
  return result.toList

-- protobufView widens a float leaf to a CEL double before applying the
-- default. Use the same carrier for every absent ancestor.
private def missing (last : Field) :=
  if last.ty == .f32 then "(Float.ofBits 0)" else fallback last

private def nested (last : Field) (x : String) : List Field → FieldView
  | [] => ⟨x,"true",none⟩
  | [f] => protobufView f (x ++ "." ++ ident (f.oneof.getD f.name))
  | f :: fs =>
    let storage := x ++ "." ++ ident (f.oneof.getD f.name)
    let pat := if f.oneof.isSome then s!"(.{ident f.name} child)" else "child"
    let v := nested last "child" fs
    let read := fun (body missing : String) =>
      s!"(match {storage} with | some {pat} => {body} | _ => {missing})"
    -- Give Lean the result type before a parent coerces this test to Prop.
    ⟨read v.value (missing last),read v.present "false : Bool",none⟩

namespace Access

private def project (a : Access) (storage : FieldView) :=
  a.rest.foldl (fun v f => FieldView.project v.value v.receiver f) storage

private def arm? (a : Access) := a.slot.arms.find? (·.base == ident a.first.name)

private def direct (a : Access) (owner x : String) : FieldView := Id.run do
  let s := a.slot
  let storage := protobufView a.first (s.erase x)
  let mut v := storage
  if let some arm := a.arm? then
    let present := if s.arms.length == 1 then (if s.required then "true" else x ++ ".isSome")
      else if s.required then s!"({x} matches .{arm.name} _)"
      else s!"({x}.any (· matches .{arm.name} _))"
    v := {v with value := s!"({s.sum}.{arm.accessor} {x})", present}
  else if !s.getter.isEmpty then
    v := {v with value := s!"({owner}.{s.getter} {x})", present := x ++ ".isSome"}
  let some last := a.rest.getLast? | return v
  let child := nested last v.value a.rest
  let raw := a.project storage
  let ty := if last.ty == .f32 then Ty.f64 else last.ty
  let value := if ty matches .seq .. | .map .. then raw.value else
    s!"(if {v.present} then {child.value} else {missing last} : {leanType ty})"
  return ⟨value,s!"(if {v.present} then {child.present} else false)",raw.receiver⟩

public def views (l : Layout) (subject : Slot → String) : Views :=
  l.accesses.map fun a => (a.key,a.direct l.name (subject a.slot))

public def lemmas (l : Layout) : Gen (List String) := do
  let mut lemmas := []
  for a in l.accesses do
    let s := a.slot
    let raw := a.project (protobufView a.first (s.erase "x"))
    let term := fun (v : FieldView) => if a.test then v.present else v.value
    let direct := term (a.direct l.name "x")
    if direct == term raw then continue
    let name := s!"{l.schema}.schemaView{lemmas.length}"
    let mode := if s.group then (if s.required then "sum" else "group") else "optional"
    -- Normalize the selected arm on both sides before splitting an
    -- optional descendant of that arm.
    let defs := match a.arm? with
      | some arm => if a.rest.isEmpty then [] else
        [s.sum ++ "." ++ arm.accessor] ++ (s.nested.toList.map (· ++ ".toBase"))
      | none => if s.getter.isEmpty then [] else [l.name ++ "." ++ s.getter]
    line s!"pv_view {name} (x : {s.type}) {mode} {array defs}"
    line s!"  ({direct}) ({term raw})"
    lemmas := lemmas ++ [name]
  return lemmas

end Access
end Protovalidate.Codegen.Emit
