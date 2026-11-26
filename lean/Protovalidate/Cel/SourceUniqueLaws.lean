module

public import Protovalidate.Cel.SourceProof
public import Protovalidate.Cel.Unique

@[expose] public section

namespace Cel.Source.Primitives

theorem any_equal_reflect (native : Native) [Reflect α] (equal : α → α → Bool)
    (preserves : ∀ a b, Primitives.equal native (reflect a) (reflect b) = .ok (equal a b))
    (value : α) (values : List α) :
    (values.map reflect).anyM (Primitives.equal native (reflect value)) = .ok (values.any (equal value)) := by
  induction values with
  | nil => simp [pure, Except.pure]
  | cons head tail ih =>
      simp only [List.anyM_cons, List.map_cons, preserves, ih, List.any_cons,
        bind, Except.bind, pure, Except.pure]
      cases equal value head <;> simp

/-- Collection uniqueness follows from element equality, with no reflexivity
assumption. In particular, IEEE NaN may occur more than once. -/
theorem unique_reflect (native : Native) [Reflect α] (equal : α → α → Bool)
    (preserves : ∀ a b, Primitives.equal native (reflect a) (reflect b) = .ok (equal a b))
    (values : List α) :
    unique native (values.map reflect) = .ok (decide (Cel.uniqueBy equal values)) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, unique, any_equal_reflect native equal preserves,
        bind, Except.bind, pure, Except.pure]
      by_cases found : tail.any (equal head) = true
      · have present := List.any_eq_true.mp found
        obtain ⟨value, member, same⟩ := present
        have impossible : ¬ Cel.uniqueBy equal (head :: tail) := by
          intro distinct
          have different := (List.pairwise_cons.mp distinct).1 value member
          simp [same] at different
        simp [found, impossible]
      · have absent : ∀ value ∈ tail, equal head value = false := by
          intro value member
          apply Bool.eq_false_iff.mpr
          intro same
          exact found (List.any_eq_true.mpr ⟨value, member, same⟩)
        have decision : decide (∀ value ∈ tail, equal head value = false) = true :=
          decide_eq_true absent
        simp [found, ih, Cel.uniqueBy, List.pairwise_cons, decision]
        congr

theorem unique_represents (native : Native) [Reflect α] (equal : α → α → Bool)
    (preserves : ∀ a b, Primitives.equal native (reflect a) (reflect b) = .ok (equal a b))
    (values : List α) :
    RepresentsValue (some (decide (Cel.uniqueBy equal values)))
      (apply native .unique [reflect values]) := by
  change RepresentsValue _ (do pure (.boolean (← unique native (values.map reflect))))
  rw [unique_reflect native equal preserves]
  exact RepresentsValue.some _

end Cel.Source.Primitives
