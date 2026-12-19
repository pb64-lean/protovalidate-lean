module

public meta import Lean
public import Protovalidate.Codegen.Types
public meta import Protovalidate.Codegen.Lower
public import Protovalidate.Cel.SourceCertificate
meta import Protovalidate.Schema.Projection
public meta import Protovalidate.Cel.SourceMeaning
meta import Protovalidate.Cel

/-! Elaborate the checked tree to typed certificate constructors. The
source index is independently quoted from the original parse, without
looking at any lowering decisions. Lean checks the goal at that index. -/

public meta section
namespace Protovalidate.Codegen.CEL.Proof

open Lean hiding Literal
open Lean.Elab.Command
open Cel.Source Cel.Source.Compiler

abbrev T := TSyntax `term
abbrev M := CommandElabM

def term (text : String) : M T := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return ⟨stx⟩
  | .error e => throwError "invalid generated term {text}\n{e}"

private def signed (i : Int) : M T :=
  if i < 0 then `(-$(Lean.quote i.natAbs)) else pure (Lean.quote i.natAbs)

private def lit : Literal → M T
  | .null => `(Literal.null)
  | .boolean b => `(Literal.boolean $(Lean.quote b))
  | .signed i => do `(Literal.signed $(← signed i))
  | .unsigned n => `(Literal.unsigned $(Lean.quote n))
  | .double b => `(Literal.double $(Lean.quote b.toNat))
  | .string s => `(Literal.string $(Lean.quote s))
  | .bytes bs => `(Literal.bytes [$(bs.toArray.map fun b => (Lean.quote b.toNat : T)),*])

private def pairs : List T → M (Array T)
  | [] => pure #[]
  | k :: v :: xs => do return #[← `(($k,$v))] ++ (← pairs xs)
  | [_] => throwError "incomplete map entry"

def source (e : Cel.Source.Expr) : M T := fold (α := M T) (fun node children => do
  let xs ← children.toArray.mapM id
  match node with
  | .literal v => `(Cel.Source.Expr.literal $(← lit v))
  | .ident s => `(Cel.Source.Expr.ident $(Lean.quote s))
  | .select _ k b => `(Cel.Source.Expr.select $(xs[0]!) $(Lean.quote k) $(Lean.quote b))
  | .list _ => `(Cel.Source.Expr.list [$xs,*])
  | .map _ => `(Cel.Source.Expr.map [$(← pairs xs.toList),*])
  | .call op none _ => `(Cel.Source.Expr.call $(Lean.quote op) none [$xs,*])
  | .call op (some _) _ =>
    `(Cel.Source.Expr.call $(Lean.quote op) (some $(xs[0]!)) [$(xs.extract 1 xs.size),*])) e

structure Scope where
  native : T
  environment : T
  input : T
  time : T
  bound : List (String × Ident) := []

structure Code where
  value : T
  predicates : Option T := none

def Code.boolean (c : Code) : M T :=
  match c.predicates with
  | some b => pure b
  | none => `(ValueCertificate.boolean $(c.value))

private def Code.ofBoolean (b : T) : M Code := do
  return ⟨← `(BooleanCertificate.value $b), some b⟩

private def logic (conjunction : Bool) (l r : Code) : M Code := do
  let ctor := mkIdent (if conjunction then ``BooleanCertificate.and else ``BooleanCertificate.or)
  let pred ← `($ctor $(← l.boolean) $(← r.boolean))
  let value ← `(Compiler.logical $(Lean.quote conjunction) $(l.value) $(r.value))
  return ⟨value, some pred⟩

private def carrier : Ty → M T
  | .seq a _ => do `(List $(← carrier a))
  | .map k v => do `(ObservedMap $(← carrier k) $(← carrier v))
  | .null => `(NullValue)
  | .unknown | .hole | .hinted .. | .operand | .path .. => throwError "unresolved source carrier"
  | .msg n decl => do
    -- A generated message can be an actual object or a default object.
    -- Standalone carriers can also be ordinary parameterized Lean types.
    let type : T ← match decl with
      | some name => pure (mkCIdent name)
      | none => term n
    let observed ← liftTermElabM do
      let r ← Meta.mkAppM ``Schema.Object.Receiver #[← Elab.Term.elabType type]
      return (← Meta.synthInstance? (← Meta.mkAppM ``Reflect #[r])).isSome
    if observed then `(Schema.Object.Receiver $type) else pure type
  | ty => term ty.wide.label

private def projectTo (ty : Ty) (c : Code) : M T := do
  if ty == ty.wide && !(ty matches .seq .. | .map .. | .msg ..) then return c.value
  `(project $(← carrier ty) $(c.value))

private def valueOf (s : Scope) (fuel : Nat) (v : Literal) : M Code := do
  let n := s.native
  let e := s.environment
  let f := Lean.quote fuel
  let value ← match v with
    | .boolean b => return ← Code.ofBoolean (← `(BooleanCertificate.literal $n $e $f $(Lean.quote b)))
    | .double bits => return ⟨← `(floatLiteral $n $e $f $(Lean.quote bits.toNat)), none⟩
    | .null => `(NullValue.null)
    | .signed i => `(($(← signed i) : Int64))
    | .unsigned k => `(($(Lean.quote k) : UInt64))
    | .string t => pure (Lean.quote t)
    | .bytes bs => `(ByteArray.mk #[$(bs.toArray.map fun b => (Lean.quote b.toNat : T)),*])
  let law ← if v matches .bytes _ then
    `(by simp [reflect, Reflect.reflect, Literal.value, Primitives.bytes_toList])
    else `(by rfl)
  return ⟨← `(ValueCertificate.literal $n $e $f $(← lit v) $value $law), none⟩

private def Code.ofValue (v : T) (ty : Ty := .unknown) : M Code := do
  if ty.wide == ty then return ⟨v,none⟩
  return ⟨← projectTo ty ⟨v,none⟩,none⟩

private def variableCode (s : Scope) (fuel : Nat) (name : String) (ty : Ty) : M Code := do
  let n := s.native
  let e := s.environment
  let f := Lean.quote fuel
  let observed ← `(by simp [Environment.bind, Environment.forValue, *])
  if name == "now" && (s.bound.lookup name).isNone then
    return ← Code.ofValue (← `(Compiler.now $n $(s.time) $e $f $observed))
  let x : T ← match s.bound.lookup name with
    | some v => pure v
    | none => if name == "this" then pure s.input else throwError "unbound variable {name}"
  Code.ofValue (← `(ValueCertificate.input $n $e $f $(Lean.quote name) $x $observed)) ty

private def primitive (name : String) (member : Bool) (args : List T) : M Code := do
  let key := if name == "_!=_" then "_==_" else name
  let some op := primitive? key | throwError "unknown primitive {name}"
  let ctor := mkIdent (reprStr op).toName
  let key := Lean.quote key
  let value ← match member, args with
    | false, [x] => `(Compiler.unary $x $key $ctor rfl)
    | false, [x,y] => `(Compiler.binary $x $y $key $ctor rfl)
    | false, [x,y,z] => `(Compiler.ternary $x $y $z $key $ctor rfl)
    | true, [x] => `(memberUnary $x $key $ctor rfl)
    | true, [x,y] => `(memberBinary $x $y $key $ctor rfl)
    | true, [x,y,z] => `(memberTernary $x $y $z $key $ctor rfl)
    | _, _ => throwError "invalid arity for {name}"
  if name == "_!=_" then return ← Code.ofValue (← `(ValueCertificate.notEqual $value))
  Code.ofValue value

private def folded (s : Scope) (fuel : Nat) (name text : String) : M Code := do
  let n := s.native
  let e := s.environment
  let f := Lean.quote (fuel - 1)
  let t := Lean.quote text
  match name with
  | "double" =>
    let r ← match Cel.Decimal.parseBits? text with
      | none => `(none)
      | some bits => `(some $(Lean.quote bits.toNat))
    Code.ofValue (← `(parsedDoubleLiteral $n $e $f $t $r (by decide +kernel)))
  | "timestamp" =>
    let ts := Cel.timestamp text
    let x ← `(Cel.Timestamp.mk $(← signed ts.seconds.toInt) $(← signed ts.nanos.toInt))
    Code.ofValue (← `(timestampLiteral $n $e $f $t $x (by decide +kernel)))
  | "duration" =>
    let d := Cel.duration text
    let x ← `(Cel.Duration.mk $(← signed d.seconds.toInt) $(← signed d.nanos.toInt))
    Code.ofValue (← `(durationLiteral $n $e $f $t $x (by decide +kernel)))
  | _ => throwError "unsupported literal conversion {name}"

private def iteration (op : String) (receiver : T) (computedSequence : Bool) (name : String) (v : Ident)
    (pieces : List (Checked × Code)) : M Code := do
  let (x,c) :: rest := pieces | throwError "no comprehension body"
  let body ← source x.source
  let key := Lean.quote name
  if op == "all" || op == "exists" then
    let value ← `(Compiler.quantified $(Lean.quote (op == "all")) $receiver $key $body (fun $v => $(c.value)))
    if computedSequence then return ⟨value,none⟩
    let ctor := mkIdent (if op == "all" then ``Compiler.all else ``Compiler.exists)
    let pred ← `($ctor $receiver $key $body (fun $v => $(← c.boolean)))
    return ⟨value, some pred⟩
  let xs ← `(asList $receiver)
  if let [(y,d)] := rest then
    return ← Code.ofValue (← `(ValueCertificate.filteredMap $xs $key $body $(← source y.source)
      (fun $v => $(c.value)) (fun $v => $(← projectTo y.ty d))))
  let (ctor, value) ← match op with
    | "map" => pure (``ValueCertificate.listMap, ← projectTo x.ty c)
    | "filter" => pure (``ValueCertificate.listFilter, c.value)
    | "exists_one" => pure (``ValueCertificate.existsOne, c.value)
    | "existsOne" => pure (``ValueCertificate.existsOneAlias, c.value)
    | _ => throwError "unsupported comprehension {op}"
  Code.ofValue (← `($(mkIdent ctor) $xs $key $body (fun $v => $value)))

/-- Combine consecutive message selections into one observation. The
receiver may itself be a conditional, lookup, or comprehension element. -/
private def selection (child : Nat → Checked → M Code) (fuel : Nat) (original : Cel.Source.Expr)
    (x : Checked) (last : String) (ty : Ty) (presence : Bool) : M Code := do
  let key := Lean.quote last
  if x.ty matches .map .. then
    let r := (← child 0 x).value
    if presence then return ← Code.ofValue (← `(mapHas $r $key))
    return ← Code.ofValue (← `(mapSelect $r $key)) ty
  let mut receiver := x
  let mut fields := []
  let mut wrappers := 0
  for _ in [:depth x.source] do
    match receiver.source, receiver.args with
    | .call "dyn" none _, [r] => wrappers := wrappers + 1; receiver := r
    | .select _ k _, [r] =>
      if r.ty matches .map .. then break
      fields := k :: fields
      receiver := r
    | _, _ => break
  let r := (← child (fields.length + wrappers) receiver).value
  let chain ← if presence then `(Compiler.has $r $(Lean.quote fields) $key)
              else `(Compiler.read $r $(Lean.quote (fields ++ [last])))
  -- A transparent dyn between fields consumes fuel. Restore the exact
  -- original index, with the kernel checking equality of both evaluations.
  if wrappers == 0 then return ← Code.ofValue chain ty
  Code.ofValue (← `(ValueCertificate.atSource $chain $(Lean.quote fuel) $(← source original) rfl)) ty

private def mapEntries (items : List T) (nil : T) : M T := do
  match items with
  | [] => return nil
  | k :: v :: xs => `(PairSequenceCertificate.cons $k $v $(← mapEntries xs nil))
  | [_] => throwError "missing map value"

private def emptyMapList : Cel.Source.Expr → Bool
  | .call "dyn" none [a] => emptyMapList a
  | .call "_?_:_" none [_,a,b] => emptyMapList a && emptyMapList b
  | .list xs => xs.all emptyLiteral
  | _ => false
where
  emptyLiteral : Cel.Source.Expr → Bool
    | .call "dyn" none [x] => emptyLiteral x
    | .map [] => true
    | _ => false

def build (s : Scope) (fuel : Nat) (x : Checked) (emptyMaps := false) : M Code := do
  let f+1 := fuel | throwError "insufficient certificate depth"
  let sub := fun a => build s f a
  let val := fun a => do return (← sub a).value
  let projected := fun (a : Checked) => do projectTo a.ty (← sub a)
  let select := selection (fun n a => build s (f - n) a) fuel x.source
  let n := s.native
  let e := s.environment
  let k := Lean.quote f
  let ty := x.ty
  match x.source,x.args with
  | .literal v,_ => valueOf s f v
  | .ident v,_ => variableCode s f v x.ty
  | .select _ key _,[a] => select a key x.ty false
  | .list _,xs =>
    let t ← if emptyMaps then
      let .map key elem := ty.element | throwError "expected map"
      `(EmptyMap $(← carrier key) $(← carrier elem))
      else carrier ty.element
    let mut result ← `(SequenceCertificate.nil (α := $t) $n $e $k)
    for a in xs.reverse do
      let piece ← sub a
      let item ← if emptyMaps then `(emptyMap $(piece.value) rfl) else projectTo ty.element piece
      result ← `(SequenceCertificate.cons $item $result)
    Code.ofValue (← `(SequenceCertificate.finish $result))
  | .map _,xs =>
    let .map key elem := ty | throwError "expected map"
    let nil ← `(PairSequenceCertificate.nil (α := $(← carrier key)) (β := $(← carrier elem)) $n $e $k)
    let items ← xs.mapIdxM fun i a => do
      let goal := if i % 2 == 0 then key else elem
      projectTo goal (← sub a)
    Code.ofValue (← `(PairSequenceCertificate.finish $(← mapEntries items nil)))
  | .call "has" none _,[.node (.select _ key _) _ [a] ..] => select a key .bool true
  | .call "dyn" none _,[a] =>
    let inner := (← build s f a emptyMaps).value
    Code.ofValue (← `(ValueCertificate.dyn $inner))
  | .call "!_" ..,[a] =>
    let c ← sub a
    return ⟨← `(Compiler.negated $(c.value)), some (← `(BooleanCertificate.not $(← c.boolean)))⟩
  | .call "_&&_" ..,[a,b] => logic true (← sub a) (← sub b)
  | .call "_||_" ..,[a,b] => logic false (← sub a) (← sub b)
  | .call "_?_:_" ..,[c,a,b] =>
    -- A conditional whose two branches are null retains NullValue.
    let dynamic := ty != .null && (a.nullable || b.nullable)
    let branch := fun item => do
      let child ← build s f item emptyMaps
      if emptyMaps then return child.value
      if dynamic then `(Compiler.dynamic $(child.value))
      else projectTo ty child
    Code.ofValue (← `(ValueCertificate.conditional $(← val c) $(← branch a) $(← branch b)))
  | .call "_[_]" ..,[a,b] => Code.ofValue (← `(Compiler.index $(← val a) $(← val b))) x.ty
  | .call "@in" ..,[a,b] =>
    let needle ← projected a
    if b.ty matches .map .. then
      return ← Code.ofValue (← `(observedMapMembership $needle (asObservedMap $(← val b)) "@in" (by simp)))
    let empty := (a.ty matches .map ..) && emptyMapList b.source
    let items ← build s f b empty
    let haystack ← if empty then pure items.value else projectTo b.ty items
    Code.ofValue (← `(Compiler.membership $needle $haystack "@in" (by simp)))
  | .call "contains" recv _,[a,b] =>
    if a.ty matches .seq .. then
      return ← primitive "contains" recv.isSome [← projected a, ← projected b]
    primitive "contains" recv.isSome [← val a, ← val b]
  | .call "matches" recv _,[a,.node (.literal (.string pattern)) ..] =>
    let str := Lean.quote pattern
    let p ← `(ValueCertificate.literal $n $e $(Lean.quote (f-1)) (.string $str)
      (⟨$str,by decide +kernel⟩ : RegexPattern) rfl)
    primitive "matches" recv.isSome [← val a,p]
  | .call op (some _) (.ident key :: _), a::ys =>
    if !comprehension op then return ← primitive op true (← x.args.mapM val)
    if a.source.emptyCollection then
      let answer ← if ty == .bool then pure (Lean.quote (op == "all") : T)
        else `(([] : $(← carrier ty)))
      return ← Code.ofValue (← `(ValueCertificate.emptyTraversal $(← val a)
        $(← source x.source) $answer rfl rfl (by first | rfl | simp only [filterM_empty] <;> rfl)))
    let binder := mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s!"item{s.bound.length}"))
    let env ← `(Cel.Source.Environment.bind $e $(Lean.quote key) (reflect $binder))
    let inner := {s with environment := env, bound := (key,binder)::s.bound}
    let pieces ← ys.mapM fun y => do return (y, ← build inner f y)
    iteration op (← val a) a.computedSequence key binder pieces
  | .call op recv _,xs =>
    if let [.node (.literal (.string text)) ..] := xs then
      if ["timestamp","duration","double"].contains op then return ← folded s f op text
    if let [a,b] := xs then
      -- A conditional with an explicit null arm already reflects to Value.
      -- The null comparison law accepts that carrier directly.
      let equality := (op == "_==_" || op == "_!=_") && a.ty != .null && b.ty != .null
      if equality || (op == "_+_" && (ty matches .seq ..)) then
        return ← primitive op recv.isSome [← projected a, ← projected b]
    let arg := if op == "unique" then projected else val
    primitive op recv.isSome (← xs.mapM arg)
  | _,_ => throwError "invalid certificate input"
termination_by fuel
decreasing_by all_goals omega

end Protovalidate.Codegen.CEL.Proof
