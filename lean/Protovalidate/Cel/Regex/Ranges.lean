module

public import Protovalidate.Cel.Regex

/-! Negation works on arbitrary unions of intervals, even with duplicates
and overlaps, and includes the full Unicode range. -/

namespace Cel.Regex.Ranges

def Ordered (xs : Ranges) := xs.Pairwise (fun a b => a.1 ≤ b.1)

private def leStart (x y : Nat × Nat) := decide (x.1 ≤ y.1)

theorem merge_eq (a b : Ranges) : merge a b = List.merge a b leStart := by
  induction a,b using merge.induct <;> rw [merge] <;> simp_all [leStart] <;> omega

theorem merge_order (a b : Ranges) (l : Ordered a) (r : Ordered b) : Ordered (merge a b) := by
  rw [merge_eq]
  have trans : ∀ a b c, leStart a b → leStart b c → leStart a c := by
    simp only [leStart, decide_eq_true_eq]; intros; omega
  have total : ∀ a b, (leStart a b || leStart b a) = true := by
    simp only [leStart, Bool.or_eq_true, decide_eq_true_eq]; intros; omega
  simpa only [Ordered, leStart, decide_eq_true_eq] using List.pairwise_merge trans total a b
    (by simpa only [Ordered, leStart, decide_eq_true_eq] using l)
    (by simpa only [Ordered, leStart, decide_eq_true_eq] using r)

theorem sorted_spec (xs : Ranges) : Ordered xs.sorted ∧ ∀ r, r ∈ xs.sorted ↔ r ∈ xs := by
  induction xs using sorted.induct with
  | case1 xs short =>
    rw [sorted, dite_eq_left short]
    refine ⟨?_, fun _ => Iff.rfl⟩
    match xs with
    | [] | [_] => simp [Ordered]
    | _ :: _ :: _ => simp at short; omega
  | case2 xs long mid l r =>
    rw [sorted, dite_eq_right long]
    exact ⟨merge_order _ _ l.1 r.1, fun z => by
      rw [merge_eq, List.mem_merge, l.2, r.2, ← List.mem_append, List.take_append_drop]⟩

theorem test_cons (rs : Ranges) (lo hi : Nat) (c : Char) :
    test ((lo, hi) :: rs) c = true ↔ lo ≤ c.toNat ∧ c.toNat ≤ hi ∨ rs.test c := by
  simp [test]

theorem test_gaps (c : Char) (rs acc : Ranges) (next : Nat) (order : Ordered rs) :
    (gaps next acc rs).test c = true ↔ acc.test c ∨ next ≤ c.toNat ∧ ¬ rs.test c := by
  induction rs generalizing acc next with
  | nil =>
    have valid : Nat.isValidChar c.toNat := c.valid
    unfold Nat.isValidChar at valid
    rw [gaps]
    cases ha : acc.test c <;> split <;> simp [test_cons, ha, show test [] c = false by rfl] <;> omega
  | cons r rs ih =>
    obtain ⟨lo, hi⟩ := r
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp order
    have after : test rs c = true → lo ≤ c.toNat := by
      simp only [test, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨z, mem, left, _⟩
      exact Nat.le_trans (le z mem) left
    rw [gaps, ih _ _ tail, test_cons]
    cases ha : acc.test c <;> cases hr : test rs c <;> split <;>
      simp_all [test_cons] <;> omega

public theorem test_complement (rs : Ranges) (c : Char) :
    rs.complement.test c = !rs.test c := by
  obtain ⟨order, mem⟩ := sorted_spec rs
  apply Bool.eq_iff_iff.mpr
  rw [complement, test_gaps _ _ _ _ order]
  simp [test, mem]

end Cel.Regex.Ranges
