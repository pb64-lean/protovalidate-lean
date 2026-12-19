module

public import Protovalidate.Cel.Regex.Meaning

/-! The visited set computes epsilon closure, including cycles. Each
recursive descent strictly reduces the number of unvisited instructions. -/

namespace Cel.Regex

variable {p : Prog} {w : List Char} {i pc entry fuel : Nat}
  {s t u : Array Bool} {xs ys : List Nat} {c : Char}

def Active (s : Array Bool) (pc : Nat) := s[pc]? = some true

def Closed (p : Prog) (w : List Char) (i : Nat) (s : Array Bool) (pc : Nat) :=
  ∀ q ∈ epsilon p i w.length pc, q < p.size → Active s q

def Ready (p : Prog) (w : List Char) (i : Nat) (s : Array Bool) :=
  s.size = p.size ∧ ∀ pc, Active s pc → Closed p w i s pc

def Hit (p : Prog) (w : List Char) (i : Nat) (s : Array Bool) :=
  ∃ pc, Active s pc ∧ Accept p w pc i

/-- The initial set can have open edges during recursion. Only newly
visited instructions must be closed by a call. -/
structure Adds (p : Prog) (w : List Char) (i : Nat) (s t : Array Bool) (xs : List Nat) : Prop where
  size : t.size = s.size
  count : t.count false ≤ s.count false
  keep : ∀ pc, Active s pc → Active t pc
  visit : ∀ pc ∈ xs, pc < p.size → Active t pc
  close : ∀ pc, Active t pc → Active s pc ∨ Closed p w i t pc
  sound : Hit p w i t → Hit p w i s ∨ ∃ pc ∈ xs, Accept p w pc i

theorem Closed.mono (cl : Closed p w i s pc) (keep : ∀ q, Active s q → Active t q) :
    Closed p w i t pc := fun q edge lt => keep q (cl q edge lt)

namespace Adds

theorem same (h : ∀ pc ∈ xs, pc < p.size → Active s pc) : Adds p w i s s xs :=
  ⟨rfl, Nat.le_refl _, fun _ => id, h, fun _ => Or.inl, Or.inl⟩

theorem append (l : Adds p w i s t xs) (r : Adds p w i t u ys) :
    Adds p w i s u (xs ++ ys) where
  size := r.size.trans l.size
  count := Nat.le_trans r.count l.count
  keep pc a := r.keep pc (l.keep pc a)
  visit pc mem valid := by
    rcases List.mem_append.mp mem with a | b
    · exact r.keep _ (l.visit _ a valid)
    · exact r.visit _ b valid
  close pc h := by
    rcases r.close pc h with old | cl
    · exact (l.close pc old).imp_right fun open' => open'.mono r.keep
    exact .inr cl
  sound h := by
    rcases r.sound h with old | ⟨pc, mem, run⟩
    · exact (l.sound old).imp_right fun ⟨q, a, acc⟩ => ⟨q, List.mem_append_left _ a, acc⟩
    exact .inr ⟨pc, List.mem_append_right _ mem, run⟩

theorem fold (addOne : ∀ {s : Array Bool} (pc : Nat), s.size = p.size → s.count false < fuel →
    Adds p w i s (add p i w.length fuel s pc) [pc]) (xs : List Nat)
    (size : s.size = p.size) (lt : s.count false < fuel) :
    Adds p w i s (xs.foldl (add p i w.length fuel) s) xs := by
  induction xs generalizing s with
  | nil => exact same (by simp)
  | cons x xs ih =>
    have a := addOne x size lt
    exact a.append (ih (a.size.trans size) (Nat.lt_of_le_of_lt a.count lt))

theorem one (pc : Nat) (size : s.size = p.size) (lt : s.count false < fuel) :
    Adds p w i s (add p i w.length fuel s pc) [pc] := by
  induction fuel generalizing pc s with
  | zero => omega
  | succ n ih =>
    rw [add]
    split
    · rename_i valid
      split
      · rename_i seen
        apply same
        simp [Active, Array.getElem?_eq_getElem valid, seen]
      · rename_i pending
        have unvisited := Bool.eq_false_iff.mpr pending
        have pos : 0 < s.count false := Array.count_pos_iff.mpr
          (Array.mem_iff_getElem.mpr ⟨pc, valid, unvisited⟩)
        have count : (s.set pc true).count false = s.count false - 1 := by
          simp [Array.count_set, unvisited]
        have edges := fold ih (epsilon p i w.length pc)
          (show (s.set pc true).size = p.size by simp [size]) (by omega)
        have root := edges.keep pc (by simp [Active])
        have marked (q) (h : Active (s.set pc true) q) : q = pc ∨ Active s q := by
          by_cases eq : pc = q
          · exact .inl eq.symm
          · exact .inr (by simpa [Active, Array.getElem?_set_ne valid eq] using h)
        refine ⟨edges.size.trans (by simp), Nat.le_trans edges.count (by omega), ?_, ?_, ?_, ?_⟩
        · intro q old
          apply edges.keep
          unfold Active at old
          simp [Active, Array.getElem?_set, old]
        · simpa using fun _ => root
        · intro q h
          rcases edges.close q h with seen | cl
          · rcases marked q seen with rfl | old
            · exact .inr edges.visit
            · exact .inl old
          exact .inr cl
        · intro hit
          rcases edges.sound hit with ⟨q, seen, run⟩ | ⟨q, edge, run⟩
          · rcases marked q seen with rfl | old
            · exact .inr ⟨_, by simp, run⟩
            · exact .inl ⟨_, old, run⟩
          exact .inr ⟨pc, by simp, Accept.jump edge run⟩
    · rename_i invalid
      exact same (by simp [← size, invalid])

end Adds

theorem fromEmpty (p : Prog) (w : List Char) (i : Nat) (xs : List Nat) :
    let out := xs.foldl (add p i w.length (p.size+1)) (emptySet p.size)
    Ready p w i out ∧ (Hit p w i out ↔ ∃ pc ∈ xs, Accept p w pc i) := by
  have empty (q : Nat) : ¬ Active (emptySet p.size) q := by
    simp [Active, emptySet, Array.getElem?_replicate]
  have size : (emptySet p.size).size = p.size := by simp [emptySet]
  have added := Adds.fold (p := p) (w := w) (i := i) (fuel := p.size + 1)
    Adds.one xs size (Nat.lt_succ_of_le (Nat.le_trans Array.count_le_size (Nat.le_of_eq size)))
  refine ⟨⟨added.size.trans size, fun q h => (added.close q h).resolve_left (empty q)⟩, ?_, ?_⟩
  · exact fun hit => (added.sound hit).resolve_left fun ⟨q, a, _⟩ => empty q a
  · exact fun ⟨q, mem, acc⟩ => ⟨q, added.visit q mem acc.valid, acc⟩

theorem active_iff : s.getD pc false = true ↔ Active s pc := by
  rw [Array.getD_eq_getD_getElem?]
  unfold Active
  cases s[pc]? <;> simp

theorem done_iff : hasDone p s = true ↔ ∃ pc, Active s pc ∧ p[pc]? = some .done := by
  simp only [hasDone, List.any_eq_true, List.mem_range, Bool.and_eq_true, active_iff]
  apply exists_congr
  intro pc
  cases eq : p[pc]? with
  | none => simp
  | some inst =>
    have h : pc < p.size := (Array.getElem?_eq_some_iff.mp eq).choose
    cases inst <;> simp [h]

theorem consume_iff : consume p s c pc = some q ↔
    Active s pc ∧ ∃ f, p[pc]? = some (.char f q) ∧ f c = true := by
  simp only [consume, ← active_iff, guard]
  cases a : s.getD pc false <;> simp [show (failure : Option Unit) = none from rfl]
  cases p[pc]? with
  | none => simp
  | some inst =>
    cases inst <;> simp
    rename_i f n
    cases hf : f c <;> simp [hf, and_assoc]

def Moves (p : Prog) (w : List Char) (i : Nat) (s : Array Bool) (c : Char) :=
  ∃ pc q, consume p s c pc = some q ∧ Accept p w q (i+1)

theorem advance_correct (p : Prog) (w : List Char) (i entry : Nat) (c : Char) (s : Array Bool) :
    let out := advance p entry w.length i c s
    Ready p w (i+1) out ∧
      (Hit p w (i+1) out ↔ Moves p w i s c ∨ Accept p w entry (i+1)) := by
  have a := fromEmpty p w (i+1) ((List.range p.size).filterMap (consume p s c) ++ [entry])
  have eq : advance p entry w.length i c s =
      ((List.range p.size).filterMap (consume p s c) ++ [entry]).foldl
        (add p (i+1) w.length (p.size+1)) (emptySet p.size) := by
    simp only [advance, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_filterMap]
    congr 2
    funext t pc
    cases consume p s c pc <;> rfl
  simp only [← eq,
    List.mem_append, List.mem_filterMap, List.mem_range, List.mem_singleton] at a
  refine ⟨a.1, a.2.trans ⟨?_, ?_⟩⟩
  · rintro ⟨q, (⟨pc, _, h⟩ | rfl), accept⟩
    · exact .inl ⟨pc,q,h,accept⟩
    · exact .inr accept
  · rintro (⟨pc,q,h,acc⟩ | acc)
    · obtain ⟨_,_,op,_⟩ := consume_iff.mp h
      exact ⟨q, .inl ⟨pc,(Array.getElem?_eq_some_iff.mp op).choose,h⟩,acc⟩
    exact ⟨_,.inr rfl,acc⟩

theorem Ready.hit_iff (h : Ready p w i s) :
    Hit p w i s ↔ hasDone p s = true ∨ ∃ c, w[i]? = some c ∧ Moves p w i s c := by
  constructor
  · rintro ⟨pc, active, n, run⟩
    induction n generalizing pc with
    | zero =>
      cases run with
      | done stop => exact .inl (done_iff.mpr ⟨pc,active,stop⟩)
    | succ n ih =>
      cases run with
      | jump edge tail => exact ih _ (h.2 _ active _ edge tail.valid) tail
      | read op input ok tail =>
        exact .inr ⟨_, input, _, _, consume_iff.mpr ⟨active, _, op, ok⟩, _, tail⟩
  · rintro (done | ⟨c, input, pc, q, move, n, tail⟩)
    · obtain ⟨pc, active, op⟩ := done_iff.mp done
      exact ⟨pc, active, 0, .done op⟩
    · obtain ⟨active, _, op, ok⟩ := consume_iff.mp move
      exact ⟨pc, active, _, .read op input ok tail⟩

theorem step_correct (entry : Nat) (cs : List Char) (rest : w.drop i = cs)
    (h : Ready p w i s) :
    (hasDone p s || step p entry w.length cs i s) = true ↔
      Hit p w i s ∨ ∃ j, i < j ∧ j ≤ w.length ∧ Accept p w entry j := by
  induction cs generalizing i s with
  | nil =>
    have endPos := List.drop_eq_nil_iff.mp rest
    have no : w[i]? = none := List.getElem?_eq_none endPos
    have final : ¬ ∃ j, i < j ∧ j ≤ w.length ∧ Accept p w entry j :=
      fun ⟨_, _, _, _⟩ => by omega
    simp [step,h.hit_iff,no,final]
  | cons c tail ih =>
    have here : w[i]? = some c := by rw [← List.head?_drop, rest]; rfl
    have more : w.drop (i+1) = tail := by rw [← List.drop_drop, rest]; rfl
    have bound := (List.getElem?_eq_some_iff.mp here).choose
    have later : (∃ j, i < j ∧ j ≤ w.length ∧ Accept p w entry j) ↔
        Accept p w entry (i+1) ∨ ∃ j, i+1 < j ∧ j ≤ w.length ∧ Accept p w entry j := by
      constructor
      · rintro ⟨j, lt, le, acc⟩
        by_cases eq : j = i+1
        · exact .inl (eq ▸ acc)
        exact .inr ⟨j, by omega, le, acc⟩
      · rintro (acc | ⟨j, lt, le, acc⟩)
        · exact ⟨_, Nat.lt_succ_self _, bound, acc⟩
        exact ⟨j, by omega, le, acc⟩
    have a := advance_correct p w i entry c s
    rw [step, Bool.or_eq_true, ih more a.1, a.2, h.hit_iff, later]
    simp [here, or_assoc]

public theorem search_correct (p : Prog) (entry : Nat) (input : String) :
    search p entry input = true ↔ ∃ i ≤ input.toList.length, Accept p input.toList entry i := by
  have a := fromEmpty p input.toList 0 [entry]
  simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton, exists_eq_left] at a
  unfold search
  rw [step_correct entry input.toList (by simp) a.1, a.2]
  constructor
  · rintro (acc | ⟨j, _, le, acc⟩)
    · exact ⟨0, Nat.zero_le _, acc⟩
    · exact ⟨j, le, acc⟩
  · rintro ⟨_ | j, le, acc⟩
    · exact .inl acc
    exact .inr ⟨_, Nat.succ_pos _, le, acc⟩

end Cel.Regex
