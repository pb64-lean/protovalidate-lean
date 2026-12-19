module

public meta import Lean
meta import Protovalidate.Schema.Generated

/-! Check a native field predicate by composing the standard, custom and
child certificates. The only payload observed for an absent optional is
the protocol default, and the child's theorem is only used when present. -/

public meta section
namespace Protovalidate.Codegen.Verify
open Lean Lean.Elab.Command Schema
open Cel.Source (reflect)

/- The native declaration groups facts by storage slot and the source
groups them by descriptor number. Avoid normalizing every sub-proposition
with associativity and commutativity. Construct both maps by projection. -/
private abbrev Facts := Std.HashMap Expr Expr

private def collect (p h : Expr) (facts : Facts) : Facts :=
  match p with
  | .mdata _ body => collect body h facts
  | .app (.app (.const ``And _) a) b =>
    collect b (mkApp3 (mkConst ``And.right) a b h)
      (collect a (mkApp3 (mkConst ``And.left) a b h) (facts.insert p h))
  | _ => facts.insert p h

private def assemble (fs : Facts) (p : Expr) : MetaM Expr := do
  if let some h := fs[p]? then return h
  match p with
  | .mdata _ body => assemble fs body
  | .const ``True _ => pure (mkConst ``True.intro)
  | .app (.app (.const ``And _) a) b =>
    return mkApp4 (mkConst ``And.intro) a b (← assemble fs a) (← assemble fs b)
  | _ =>
    for (q,h) in fs do
      if ← Meta.isDefEq p q then return h
    throwError "missing native fact {p}"

private def implication (a b : Expr) : MetaM Expr :=
  Meta.withLocalDeclD `h a fun h => do
    Meta.mkLambdaFVars #[h] (← assemble (collect a h {}) b)

elab "pv_permute" : tactic => Elab.Tactic.closeMainGoalUsing `pv_permute fun target _ => do
  let some (a,b) := (← instantiateMVars target).iff? | throwError "expected equivalence"
  return mkApp4 (mkConst ``Iff.intro) a b (← implication a b) (← implication b a)

abbrev Term := TSyntax `term
abbrev Binder := TSyntax `Lean.Parser.Term.bracketedBinder

structure Context where
  native : Ident
  params : Array Binder
  instances : Array Binder
  arguments : Term
  install : TSyntax `tactic

def context (mode : Ident) (classes : Array Term) : CommandElabM Context := do
  let n := mkIdent `native
  let params ← classes.mapM fun c => `(bracketedBinder| [$c])
  if mode.getId == `formats then
    let r := mkIdent `recognized
    let arg ← `(bracketedBinder| ($r : Cel.Source.Primitives.Recognizers $n))
    let inst ← `(bracketedBinder| [Cel.Source.Compiler.Recognizes $n])
    return ⟨n,#[arg] ++ params,#[inst] ++ params,
      ← `(Cel.Source.Compiler.Recognizes.sound (native := $n)),
      ← `(tactic| letI : Cel.Source.Compiler.Recognizes $n := ⟨$r⟩)⟩
  unless mode.getId == `plain do throwError "unknown comparison context {mode}"
  return ⟨n,params,params,← `(()),← `(tactic| skip)⟩

def Context.apply (c : Context) (decl : Ident) : CommandElabM Term := do
  let n := c.native
  if c.params == c.instances then `($decl $n)
  else `($decl $n $(c.arguments))

private def leaves (stx : Syntax) : Array Ident := Id.run do
  let mut ds := #[]
  for s in stx.topDown do
    if s.isIdent && s.getId.toString.endsWith "Check" then ds := ds.push ⟨s⟩
  return ds

elab "pv_field " owner:ident idx:num mode:ident req:ident "[" classes:term,* "]"
    "(" x:ident " : " ty:term ")" "(" b:ident " : " base:term ")" "(" raw:term ")" "(" get:term ")"
    members:term:max
    "(" program:term ")" "(" present:term ")" "(" obs:term ")" "(" pred:term ")" : command => do
  let ctx ← context req classes.getElems
  let n := ctx.native
  let params := ctx.params
  let install := ctx.install
  let field := mkIdent (owner.getId.str s!"schemaField{idx.getNat}")
  let part := mkIdent (owner.getId.str s!"schemaBody{idx.getNat}")
  let law := mkIdent (field.getId.appendAfter "_preserves")
  let optional := mode.getId == `optional
  let storage ← if optional then `(Option $ty) else pure ty
  let payload := if optional then mkIdent `item else x
  let split ← if optional then
      `(tactic| (
        cases $x:ident
        case none => simp [Field.Accepts, Field.inMessageOneof, $field:ident]
        rename_i $payload:ident))
    else `(tactic| skip)
  let ds := leaves program
  elabCommand (← `(@[expose] meta def $part : Check $ty := $program))
  elabCommand (← `(theorem $law ($n : Cel.Source.Primitives.Native) $params:bracketedBinder*
      ($x : $storage) : $pred ↔ (($field).inMessageOneof $members).Accepts $present
        (MessageRules.Accepts $n ($part).source $obs) := by
    $install:tactic
    have agrees : ∀ y : $ty, ($part).pred y ↔ ($part).source.Accepts $n (reflect y) := by
      unfold $part:ident
      exact Check.agrees $n ($program : Check $ty)
    $split:tactic
    refine Iff.trans ?_ (Field.accepts_congr _ _ (agrees $payload))
    all_goals simp only [$part:ident, Check.and, Check.item, Check.pass, Check.each, Check.keys,
      Check.values, $[$ds:ident],*]
    all_goals try simp only [float_isZero $n, float32_isZero $n]
    all_goals simp [Field.Accepts, Field.inMessageOneof, $field:ident, reflect, Cel.Source.Reflect.reflect,
      IsZero, Decidable.or_iff_not_imp_left]
    all_goals try simp [← Int32.toInt_inj, ← Int64.toInt_inj, ← UInt32.toNat_inj, ← UInt64.toNat_inj]
    all_goals first | rfl | pv_permute))

  let slot := mkIdent (owner.getId.str s!"schemaFound{idx.getNat}")
  let test := mkIdent (owner.getId.str s!"schemaPart{idx.getNat}")
  let inst := mkIdent (test.getId.appendAfter "Verified")
  let desc ← `(($field).inMessageOneof $members)
  let (rules,atSlot) ← if mode.getId == `floating then
      pure (← `(Rules.implicitField $desc ($part).source), ← `(Check.atImplicit))
    else pure (← `(Rules.field $desc ($part).source), ← `(Check.atField))
  let h ← ctx.apply law
  let (testPred,proof) ← if mode.getId == `arm then do
      let p ← `(∀ $x : $ty, $get = some $x → $pred)
      let finish ← `(tactic| (
        cases $raw:term with
        | none => simp [$field:ident, Field.inMessageOneof, Field.Accepts]
        | some y =>
          cases y <;> rename_i arm <;> simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
            implies_true, Option.map, Option.getD, Option.any]
          all_goals first
            | exact $h arm
            | (solve | simp [$field:ident, Field.inMessageOneof, Field.Accepts])
            | simpa [reflect, Cel.Source.Reflect.reflect] using $h arm))
      pure (p,finish)
    else pure (← `((fun $x : $storage => $pred) $raw), ← `(tactic| exact $h $raw))
  let instances := ctx.instances
  elabCommand (← `(@[expose] meta def $test : Check $base := ⟨$rules, fun $b => $testPred⟩))
  elabCommand (← `(meta instance $inst:ident ($n : Cel.Source.Primitives.Native)
      $instances:bracketedBinder* : Check.Verified $n $test := by
    constructor
    intro $b:ident
    dsimp only [$test:ident]
    refine $atSlot $desc ($slot $b) ?_
    $proof:tactic))

end Protovalidate.Codegen.Verify
