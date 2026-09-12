module

public import Protovalidate.Cel.Boolean

public section

namespace Cel.Semantics
namespace BooleanPredicates

theorem literal_represents (b : Bool) : (literal b).Represents (.value b) := by
  cases b <;> simp [Represents, literal]

theorem error_represents : error.Represents .error := by
  simp [Represents, error]

theorem not_represents {p : BooleanPredicates} {v : BooleanResult}
    (h : p.Represents v) : p.not.Represents v.not := by
  rcases h with ⟨ht, hf⟩
  cases v with
  | error => simp_all [Represents, not, BooleanResult.not]
  | value b => cases b <;> simp_all [Represents, not, BooleanResult.not]

theorem and_represents {p q : BooleanPredicates} {v w : BooleanResult}
    (hp : p.Represents v) (hq : q.Represents w) :
    (p.and q).Represents (v.and w) := by
  rcases hp with ⟨pt, pf⟩
  rcases hq with ⟨qt, qf⟩
  cases v with
  | error =>
    cases w with
    | error => simp_all [Represents, and, BooleanResult.and]
    | value b => cases b <;> simp_all [Represents, and, BooleanResult.and]
  | value a =>
    cases a <;> cases w with
    | error => simp_all [Represents, and, BooleanResult.and]
    | value b => cases b <;> simp_all [Represents, and, BooleanResult.and]

theorem or_represents {p q : BooleanPredicates} {v w : BooleanResult}
    (hp : p.Represents v) (hq : q.Represents w) :
    (p.or q).Represents (v.or w) := by
  rcases hp with ⟨pt, pf⟩
  rcases hq with ⟨qt, qf⟩
  cases v with
  | error =>
    cases w with
    | error => simp_all [Represents, or, BooleanResult.or]
    | value b => cases b <;> simp_all [Represents, or, BooleanResult.or]
  | value a =>
    cases a <;> cases w with
    | error => simp_all [Represents, or, BooleanResult.or]
    | value b => cases b <;> simp_all [Represents, or, BooleanResult.or]

theorem equal_represents {p q : BooleanPredicates} {v w : BooleanResult}
    (hp : p.Represents v) (hq : q.Represents w) :
    (p.equal q).Represents (v.equal w) := by
  rcases hp with ⟨pt, pf⟩
  rcases hq with ⟨qt, qf⟩
  cases v with
  | error => cases w <;> simp_all [Represents, equal, BooleanResult.equal]
  | value a =>
    cases a <;> cases w with
    | error => simp_all [Represents, equal, BooleanResult.equal]
    | value b => cases b <;> simp_all [Represents, equal, BooleanResult.equal]

theorem conditional_represents {p q r : BooleanPredicates} {v w z : BooleanResult}
    (hp : p.Represents v) (hq : q.Represents w) (hr : r.Represents z) :
    (p.conditional q r).Represents (v.conditional w z) := by
  rcases hp with ⟨pt, pf⟩
  rcases hq with ⟨qt, qf⟩
  rcases hr with ⟨rt, rf⟩
  cases v with
  | error => simp_all [Represents, conditional, BooleanResult.conditional]
  | value b => cases b <;> simp_all [Represents, conditional, BooleanResult.conditional]

theorem guarded_represents (condition : Prop) [Decidable condition]
    (body : condition → BooleanPredicates) (value : condition → BooleanResult)
    (h : ∀ evidence, (body evidence).Represents (value evidence)) :
    (guarded condition body).Represents (if h : condition then value h else .error) := by
  by_cases hc : condition
  · simpa [guarded, hc] using h hc
  · simp [Represents, guarded, hc]

theorem all_represents (values : List α) (source : α → BooleanResult)
    (target : α → BooleanPredicates)
    (elements : ∀ a ∈ values, (target a).Represents (source a)) :
    (all values target).Represents (BooleanResult.all (values.map source)) := by
  induction values with
  | nil => simp [all, Represents, BooleanResult.all]
  | cons a rest ih =>
      have ha := elements a (by simp)
      have hr := ih (fun a h => elements a (by simp [h]))
      have h := and_represents ha hr
      simpa [all, Represents, and, BooleanResult.all, List.mem_cons, or_and_right,
        exists_or, exists_eq_left, forall_eq_or_imp] using h

theorem any_represents (values : List α) (source : α → BooleanResult)
    (target : α → BooleanPredicates)
    (elements : ∀ a ∈ values, (target a).Represents (source a)) :
    (any values target).Represents (BooleanResult.any (values.map source)) := by
  induction values with
  | nil => simp [any, Represents, BooleanResult.any]
  | cons a rest ih =>
      have ha := elements a (by simp)
      have hr := ih (fun a h => elements a (by simp [h]))
      have h := or_represents ha hr
      simpa [any, Represents, or, BooleanResult.any, List.mem_cons, or_and_right,
        exists_or, exists_eq_left, forall_eq_or_imp] using h

theorem represents_exclusive {p : BooleanPredicates} {v : BooleanResult}
    (h : p.Represents v) : ¬ (p.isTrue ∧ p.isFalse) := by
  rintro ⟨ht, hf⟩
  have ht' := h.1.mp ht
  have hf' := h.2.mp hf
  rw [ht'] at hf'
  cases hf'

theorem represents_error {p : BooleanPredicates} {v : BooleanResult}
    (h : p.Represents v) : (¬ p.isTrue ∧ ¬ p.isFalse) ↔ v = .error := by
  rcases h with ⟨ht, hf⟩
  cases v with
  | error => simp_all
  | value b => cases b <;> simp_all

end BooleanPredicates

/-- Composition preserves true, false, and error results, given the individual
scalar/collection operation certificates. -/
theorem BooleanExpr.predicates_represents (expression : BooleanExpr Atom)
    (source : Atom → BooleanResult) (target : Atom → BooleanPredicates)
    (atoms : ∀ a, (target a).Represents (source a)) :
    (expression.predicates target).Represents (expression.eval source) := by
  induction expression with
  | atom a => exact atoms a
  | literal b => exact BooleanPredicates.literal_represents b
  | not a ih => exact BooleanPredicates.not_represents ih
  | and a b ih₁ ih₂ => exact BooleanPredicates.and_represents ih₁ ih₂
  | or a b ih₁ ih₂ => exact BooleanPredicates.or_represents ih₁ ih₂
  | equal a b ih₁ ih₂ => exact BooleanPredicates.equal_represents ih₁ ih₂
  | conditional c a b ih₁ ih₂ ih₃ =>
      exact BooleanPredicates.conditional_represents ih₁ ih₂ ih₃

theorem BooleanExpr.acceptance_iff (expression : BooleanExpr Atom)
    (source : Atom → BooleanResult) (target : Atom → BooleanPredicates)
    (atoms : ∀ a, (target a).Represents (source a)) :
    (expression.predicates target).isTrue ↔ expression.eval source = .value true :=
  (expression.predicates_represents source target atoms).1

theorem BooleanExpr.error_iff (expression : BooleanExpr Atom)
    (source : Atom → BooleanResult) (target : Atom → BooleanPredicates)
    (atoms : ∀ a, (target a).Represents (source a)) :
    (¬ (expression.predicates target).isTrue ∧
      ¬ (expression.predicates target).isFalse) ↔ expression.eval source = .error :=
  BooleanPredicates.represents_error (expression.predicates_represents source target atoms)

end Cel.Semantics
