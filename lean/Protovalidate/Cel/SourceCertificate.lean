module

public import Protovalidate.Cel.SourceProjection
public import Protovalidate.Cel.SourceCompilerFormats
public import Protovalidate.Cel.SourceCompilerTime

/-! The interface between lowering and the evaluator. Derive both
successful outcomes and the error case from one indexed certificate. -/

@[expose] public section
namespace Cel.Source

namespace Compiler
open Cel.Semantics

/-- Value forms for use under other Boolean operators. Keep each
operand intact while reusing the corresponding two-predicate proof. -/
def logical (conjunction : Bool)
    (l : ValueCertificate native env fuel left Bool)
    (r : ValueCertificate native env fuel right Bool) :
    ValueCertificate native env (fuel + 1)
      (.call (if conjunction then "_&&_" else "_||_") none [left, right]) Bool where
  value := Cel.logical conjunction l.value r.value
  correct := by
    classical
    cases conjunction
    · suffices Cel.logical false l.value r.value = (l.boolean.or r.boolean).value.value by
        rw [this]; exact (l.boolean.or r.boolean).value.correct
      simp [Cel.logical, BooleanCertificate.value]
      congr
    · suffices Cel.logical true l.value r.value = (l.boolean.and r.boolean).value.value by
        rw [this]; exact (l.boolean.and r.boolean).value.correct
      simp [Cel.logical, BooleanCertificate.value]
      congr

def negated (p : ValueCertificate native env fuel source Bool) :
    ValueCertificate native env (fuel + 1) (.call "!_" none [source]) Bool where
  value := p.value.map Bool.not
  correct := by
    classical
    have h := p.boolean.not.value.correct
    cases hval : p.value with
    | none => simpa [BooleanCertificate.value, ValueCertificate.boolean, BooleanCertificate.not, BooleanPredicates.not, hval] using h
    | some b => cases b <;>
        simpa [BooleanCertificate.value, ValueCertificate.boolean, BooleanCertificate.not, BooleanPredicates.not, hval] using h

theorem quantify_all (xs : List α) (p : α → Option Bool) :
    Cel.quantify true xs p =
      if ∀ x ∈ xs, p x = some true then some true
      else if ∃ x ∈ xs, p x = some false then some false else none := by
  simp [Cel.quantify]

theorem quantify_exists (xs : List α) (p : α → Option Bool) :
    Cel.quantify false xs p =
      if ∃ x ∈ xs, p x = some true then some true
      else if ∀ x ∈ xs, p x = some false then some false else none := by
  by_cases h : ∀ x ∈ xs, p x = some false
  · have no : ¬ ∃ x ∈ xs, p x = some true := by
      rintro ⟨x,hx,h'⟩
      simp [h x hx] at h'
    simp [Cel.quantify, no]
  simp [Cel.quantify, h]

-- An error in the receiver is handled before this comparison. In the
-- body only a successful witness to the opposite result absorbs errors.
theorem quantify_result (universal : Bool) (xs : List α) (p : α → Option Bool) (b : Bool) :
    Cel.quantify universal xs p = some b ↔
      if b = universal then ∀ x ∈ xs, p x = some b else ∃ x ∈ xs, p x = some b := by
  cases universal <;> cases b <;> simp [Cel.quantify] <;> split <;> simp_all <;> grind

-- A total body permits the ordinary propositional form in public refinements.
theorem quantify_singleton (c : Bool) (x : α) (p : α → Option Bool) :
    Cel.quantify c [x] p = p x := by
  cases c <;> simp [quantify_all, quantify_exists] <;>
    cases p x with
    | none => rfl
    | some b => cases b <;> rfl

theorem logical_some (c a b : Bool) :
    Cel.logical c (some a) (some b) = some (if c then a && b else a || b) := by
  cases c <;> cases a <;> cases b <;> rfl

-- Like quantify_result, this also covers an error on either side.
theorem logical_result (c : Bool) (l r : Option Bool) (b : Bool) :
    Cel.logical c l r = some b ↔
      if b = c then l = some b ∧ r = some b else l = some b ∨ r = some b := by
  cases c <;> cases b <;> simp [Cel.logical] <;> grind

theorem quantify_all_some (xs : List α) (p : α → Bool) :
    Cel.quantify true xs (fun x => some (p x)) = some (decide (∀ x ∈ xs, p x = true)) := by
  rw [quantify_all]
  simp only [Option.some.injEq, ← List.all_eq_true]
  cases h : xs.all p <;> simp_all

theorem quantify_exists_some (xs : List α) (p : α → Bool) :
    Cel.quantify false xs (fun x => some (p x)) = some (decide (∃ x ∈ xs, p x = true)) := by
  rw [quantify_exists]
  simp only [Option.some.injEq, ← List.any_eq_true]
  cases h : xs.any p <;> simp_all

/-- Certificate for using a quantifier as an error-sensitive Boolean value. -/
def quantified [Reflect α] [Reflect β] [Elements β α] (universal : Bool)
    (receiver : ValueCertificate native environment fuel receiverSource β)
    (name : String) (body : Expr)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body Bool) :
    ValueCertificate native environment (fuel + 1)
      (.call (if universal then "all" else "exists") (some receiverSource) [.ident name, body]) Bool where
  value := receiver.value.bind fun xs =>
    Cel.quantify universal (Elements.values xs) fun x => (element x).value
  correct := by
    classical
    let p := fun x => (element x).boolean
    cases universal
    · have h := (Compiler.exists receiver name body p).value.correct
      cases hxs : receiver.value <;> simpa [BooleanCertificate.value, Compiler.exists, hxs,
        BooleanPredicates.error, BooleanPredicates.any, p, ValueCertificate.boolean, quantify_exists] using h
    · have h := (Compiler.all receiver name body p).value.correct
      cases hxs : receiver.value <;> simpa [BooleanCertificate.value, Compiler.all, hxs,
        BooleanPredicates.error, BooleanPredicates.all, p, ValueCertificate.boolean, quantify_all] using h

end Compiler

theorem listEqBy_compare (a : List α) (b : List β) (cmp : α → β → Bool) :
    Cel.listEqBy a b cmp = Compiler.listCompare a b cmp := rfl

theorem bind_guard (xs : Option α) (f : α → Option β) (y : β) :
    xs.bind f = some y ↔ if h : xs.isSome then f (xs.get h) = some y else False := by
  cases xs <;> simp

-- Normalize indexed computations under their own witnesses. Splitting
-- each lookup first would duplicate every remaining branch of a predicate.
theorem bind_lookup {ρ : Type _} {ι : Type _} {α : Type _} {β : Type _} {dom : ρ → ι → Prop}
    [GetElem? ρ ι α dom] (xs : ρ) (i : ι) (f : α → Option β) :
    xs[i]?.bind f = if h : xs[i]?.isSome then f (xs[i]?.get h) else none := by
  generalize xs[i]? = o
  cases o <;> rfl

theorem guarded_get (o : Option α) :
    (if h : o.isSome then some (o.get h) else none) = o := by
  cases o <;> rfl

theorem bind_dite_none (p : Prop) [Decidable p] (a : p → Option α) (f : α → Option β) :
    (if h : p then a h else none).bind f = if h : p then (a h).bind f else none := by
  by_cases h : p <;> simp [h]

theorem bind_guarded (p : Prop) [Decidable p] (x : α) (f : α → Option β) :
    (if p then some x else none).bind f = if p then f x else none := by
  split <;> rfl

-- A shared Boolean result can be used in a traversal only after every
-- element passes its guard. The default is unreachable on that path.
private theorem guard_getD (o : Option Bool) :
    (if o.isSome then some (o.getD false) else none) = o := by cases o <;> rfl

theorem mapM_outcome (xs : List α) (f : α → Option Bool) :
    xs.mapM f = if ∀ x ∈ xs, (f x).isSome then some (xs.map fun x => (f x).getD false) else none := by
  simpa only [guard_getD] using
    Compiler.option_mapM_guard xs (fun x => (f x).isSome) (fun x => (f x).getD false)

theorem filterM_outcome (xs : List α) (f : α → Option Bool) :
    xs.filterM f = if ∀ x ∈ xs, (f x).isSome then some (xs.filter fun x => (f x).getD false) else none := by
  simpa only [guard_getD] using
    Compiler.option_filterM_guard xs (fun x => (f x).isSome) (fun x => (f x).getD false)

theorem exists_guard (xs : Option α) (p : α → Prop) :
    (∃ x, xs = some x ∧ p x) ↔ ∃ h : xs.isSome, p (xs.get h) := by
  cases xs <;> simp

theorem dite_guard_eq_some (p : Prop) [Decidable p] (a : p → Option α) (y : α) :
    (if h : p then a h else none) = some y ↔ if h : p then a h = some y else False := by
  by_cases h : p <;> simp [h]

theorem guard_eq_some (condition : Prop) [Decidable condition] (body : Option α) (y : α) :
    (if condition then body else none) = some y ↔ if condition then body = some y else False := by
  split <;> simp

/-- Push a test of the result into a conditional, including under a
comprehension binder where splitting on the condition is unavailable. -/
theorem conditional_true (p : Prop) [Decidable p] (a b : Bool) :
    (if p then some a else some b) = some true ↔ (if p then a = true else b = true) := by
  split <;> simp

theorem conditional_false (p : Prop) [Decidable p] (a b : Bool) :
    (if p then some a else some b) = some false ↔ ¬(if p then a = true else b = true) := by
  split <;> simp

theorem listCompare_cons_right (xs : List α) (y : β) (ys : List β) (cmp : α → β → Bool) :
    Compiler.listCompare xs (y :: ys) cmp =
      (xs.head?.any (fun x => cmp x y) && Compiler.listCompare xs.tail ys cmp) := by
  cases xs <;> simp [Compiler.listCompare, Bool.and_left_comm]

theorem listCompare_nil_right (xs : List α) (cmp : α → β → Bool) :
    Compiler.listCompare xs [] cmp = xs.isEmpty := by
  cases xs <;> simp [Compiler.listCompare]

structure Certified (native : Primitives.Native) (env : Environment) (fuel : Nat)
    (source : Expr) (yes no : Prop) : Prop where
  positive : yes ↔ eval native fuel env source = .ok (.boolean true)
  negative : no ↔ eval native fuel env source = .ok (.boolean false)
  failure : ¬ yes ∧ ¬ no ↔ ∃ fault, eval native fuel env source = .error fault

theorem BooleanCertificate.certify (code : BooleanCertificate native env fuel source)
    (yes no : Prop) (matchesTrue : yes ↔ code.predicates.isTrue)
    (matchesFalse : no ↔ code.predicates.isFalse) : Certified native env fuel source yes no := by
  have pos := matchesTrue.trans (code.correct.1.trans (booleanResult_eq _ true))
  have neg := matchesFalse.trans (code.correct.2.trans (booleanResult_eq _ false))
  refine ⟨pos, neg, ?_⟩
  rw [pos, neg]
  cases eq : eval native fuel env source with
  | ok value =>
    obtain ⟨b,rfl⟩ := code.typed value eq
    cases b <;> simp
  | error => simp

theorem Certified.acceptance (c : Certified native env fuel source yes no) :
    yes ↔ accepts (eval native fuel env source) :=
  c.positive.trans ((booleanResult_eq _ true).symm.trans (accepts_iff_booleanResult _).symm)

end Cel.Source
