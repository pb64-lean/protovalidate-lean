module

public import Protovalidate.Cel.Regex.Meaning

/-! Correctness of backwards compilation with arbitrary continuations. -/

public section
namespace Cel.Regex

variable {p : Prog} {w : List Char} {a b : Span} {pc x y next : Nat}

/-- A fragment can be entered exactly when its continuation accepts at
some matching end offset. The forward direction also accounts for the
length of the path, so an empty match cannot justify an infinite loop. -/
structure Models (p : Prog) (w : List Char) (a : Span) (pc next : Nat) : Prop where
  forward : ∀ {i n}, Run p w n pc i → ∃ j k, k ≤ n ∧ a i j ∧ Run p w k next j
  backward : ∀ {i j}, a i j → Accept p w next j → Accept p w pc i

namespace Models

theorem skip : Models p w Span.skip pc pc where
  forward h := ⟨_, _, Nat.le_refl _, rfl, h⟩
  backward h run := (show _ = _ from h) ▸ run

theorem seq (left : Models p w a x y) (right : Models p w b y next) :
    Models p w (Span.seq a b) x next where
  forward run := by
    obtain ⟨j, k, le, h, tail⟩ := left.forward run
    obtain ⟨l, m, le', h', rest⟩ := right.forward tail
    exact ⟨l, m, Nat.le_trans le' le, ⟨j, h, h'⟩, rest⟩
  backward h run := by
    obtain ⟨_, l, r⟩ := h
    exact left.backward l (right.backward r run)

theorem read {f : Char → Bool} {r : Char → Prop}
    (op : p[pc]? = some (.char f next)) (test : ∀ c, f c = true ↔ r c) :
    Models p w (Span.read w r) pc next where
  forward run := by
    cases run with
    | done stop => simp [op] at stop
    | jump edge => simp [epsilon, op] at edge
    | read instr input ok tail =>
      simp [op] at instr
      obtain ⟨rfl,rfl⟩ := instr
      exact ⟨_, _, Nat.le_succ _, ⟨_, input, (test _).mp ok, rfl⟩, tail⟩
  backward h run := by
    obtain ⟨_, input, ok, rfl⟩ := h
    obtain ⟨_, tail⟩ := run
    exact ⟨_, .read op input ((test _).mpr ok) tail⟩

theorem assertAt {atPos : Nat} (op : p[pc]? = some (.assertStart next) ∧ atPos = 0 ∨
    p[pc]? = some (.assertEnd next) ∧ atPos = w.length) :
    Models p w (fun i j => i = atPos ∧ i = j) pc next where
  forward run := by
    rcases op with ⟨op,rfl⟩ | ⟨op,rfl⟩ <;> cases run <;> simp_all [epsilon] <;>
      rename_i tail _ <;> exact ⟨_, _, Nat.le_succ _, rfl, tail⟩
  backward h run := by
    obtain ⟨rfl, rfl⟩ := h
    apply Accept.jump _ run
    rcases op with ⟨op,rfl⟩ | ⟨op,rfl⟩ <;> simp [epsilon, op]

theorem splitRun (op : p[pc]? = some (.split x y)) (run : Run p w n pc i) :
    ∃ k, k < n ∧ (Run p w k x i ∨ Run p w k y i) := by
  cases run with
  | done stop => simp [op] at stop
  | read instr => simp [op] at instr
  | jump edge tail =>
    simp [epsilon, op] at edge
    rcases edge with rfl | rfl
    · exact ⟨_, Nat.lt_succ_self _, .inl tail⟩
    · exact ⟨_, Nat.lt_succ_self _, .inr tail⟩

theorem alt (op : p[pc]? = some (.split x y)) (l : Models p w a x next)
    (r : Models p w b y next) : Models p w (Span.alt a b) pc next where
  forward run := by
    obtain ⟨k, lt, lrun | rrun⟩ := splitRun op run
    · obtain ⟨_, _, le, h, tail⟩ := l.forward lrun
      exact ⟨_, _, Nat.le_trans le (Nat.le_of_lt lt), .inl h, tail⟩
    · obtain ⟨_, _, le, h, tail⟩ := r.forward rrun
      exact ⟨_, _, Nat.le_trans le (Nat.le_of_lt lt), .inr h, tail⟩
  backward h run := by
    rcases h with u | v
    · exact Accept.jump (by simp [epsilon,op]) (l.backward u run)
    · exact Accept.jump (by simp [epsilon,op]) (r.backward v run)

theorem star (op : p[pc]? = some (.split x next)) (body : Models p w a x pc) :
    Models p w (Span.between a 0 none) pc next where
  forward {i n} run := by
    induction n using Nat.strongRecOn generalizing i with
    | ind n ih =>
      obtain ⟨k, lt, more | stop⟩ := splitRun op run
      · obtain ⟨j, l, le, h, tail⟩ := body.forward more
        obtain ⟨z, m, bound, ⟨r, _, _, copies⟩, rest⟩ := ih l (by omega) tail
        exact ⟨z, m, by omega, ⟨r+1, Nat.zero_le _, by simp, j, h, copies⟩, rest⟩
      · exact ⟨_, _, Nat.le_of_lt lt, ⟨0, Nat.zero_le _, by simp, rfl⟩, stop⟩
  backward {i j} h run := by
    obtain ⟨n, -, -, copies⟩ := h
    induction n generalizing i with
    | zero =>
      change i = j at copies
      subst i
      exact Accept.jump (by simp [epsilon, op]) run
    | succ n ih =>
      obtain ⟨_, h, tail⟩ := copies
      exact Accept.jump (by simp [epsilon, op]) (body.backward h (ih tail))

end Models

theorem Span.zeroBound (a : Span) : between a 0 (some 0) = skip := by
  funext i j
  apply propext
  simp [between, copies]

theorem Span.succBound (a : Span) (n : Nat) (hi : Option Nat) :
    between a (n+1) (hi.map Nat.succ) = seq a (between a n hi) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨_ | m, lo, up, h⟩
    · omega
    obtain ⟨k, one, rest⟩ := h
    refine ⟨k, one, m, by omega, ?_, rest⟩
    intro z hz
    exact Nat.le_of_succ_le_succ (up _ (by simp [hz]))
  · rintro ⟨k, one, m, lo, up, rest⟩
    refine ⟨m+1, by omega, ?_, k, one, rest⟩
    intro z hz
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hz
    exact Nat.succ_le_succ (up l hl)

theorem Span.optionalBound (a : Span) (n : Nat) :
    between a 0 (some (n+1)) = alt (seq a (between a 0 (some n))) skip := by
  rw [← show between a (0+1) ((some n).map Nat.succ) =
       seq a (between a 0 (some n)) from succBound ..]
  funext i j
  apply propext
  constructor
  · rintro ⟨_ | m, _, up, h⟩
    · exact .inr h
    exact .inl ⟨m+1, Nat.succ_pos _, up, h⟩
  · rintro (⟨m, _, up, h⟩ | h)
    · exact ⟨m, Nat.zero_le _, up, h⟩
    · exact ⟨0, Nat.zero_le _, by simp, h⟩

/-- Later code may patch earlier slots, but must preserve this fragment. -/
private def Region (lo : Nat) (fragment final : Prog) :=
  ∀ i, lo ≤ i → i < fragment.size → final[i]? = fragment[i]?

private def Builds (code : StateM Prog Nat) (post : Prog → Nat → Prop) : Prop :=
  ∀ start, let (k, out) := code start
           start.size ≤ out.size ∧ Region 0 start out ∧
             ∀ p, Region start.size out p → post p k

namespace Builds
variable {f : StateM Prog Nat} {g : Nat → StateM Prog Nat}
  {P Q : Prog → Nat → Prop}

private theorem bind (h : Builds f P)
    (tail : ∀ k, Builds (g k) (fun p n => P p k → Q p n)) : Builds (f >>= g) Q := by
  intro start
  obtain ⟨size, keep, spec⟩ := h start
  obtain ⟨size', keep', spec'⟩ := tail (f start).1 (f start).2
  refine ⟨Nat.le_trans size size', ?_, fun p stable => spec' p ?_ (spec p ?_)⟩
  · intro i lo hi
    exact (keep' i lo (Nat.lt_of_lt_of_le hi size)).trans (keep i lo hi)
  · exact fun i lo hi => stable i (Nat.le_trans size lo) hi
  · intro i lo hi
    exact (stable i lo (Nat.lt_of_lt_of_le hi size')).trans (keep' i (Nat.zero_le _) hi)

private theorem map (h : Builds f P) (imp : ∀ p k, P p k → Q p k) : Builds f Q := by
  intro start
  obtain ⟨size, keep, spec⟩ := h start
  exact ⟨size, keep, fun p stable => imp p _ (spec p stable)⟩

private theorem ret (k : Nat) (post : ∀ p, P p k) : Builds (pure k) P := by
  intro start
  exact ⟨Nat.le_refl _, fun _ _ _ => rfl, fun p _ => post p⟩

private theorem instruction (op : Inst) (post : ∀ p k, p[k]? = some op → P p k) :
    Builds (emit op) P := by
  intro start
  change start.size ≤ (start.push op).size ∧ Region 0 start (start.push op) ∧
    ∀ p, Region start.size (start.push op) p → P p start.size
  refine ⟨by simp, fun i _ hi => ?_, fun p stable => post p _ ?_⟩
  · simp [Array.getElem?_push, Nat.ne_of_lt hi]
  · rw [stable _ (Nat.le_refl _) (by simp), Array.getElem?_push]
    simp

end Builds

private def Compiles (w : List Char) (a : Span) (body : Fragment) :=
  ∀ next, Builds (body next) (fun p pc => Models p w a pc next)

variable {body : Fragment}

private theorem optional_chain (h : Compiles w a body) (n next : Nat) :
    Builds (chain (optional body next) n next)
      (fun p pc => Models p w (a.between 0 (some n)) pc next) := by
  induction n with
  | zero =>
    rw [chain, Span.zeroBound]
    exact Builds.ret next fun _ => Models.skip
  | succ n ih =>
    rw [chain, Span.optionalBound]
    refine Builds.bind ih fun k => Builds.bind (h k) fun x =>
      Builds.instruction (.split x next) fun _ _ op first tail => ?_
    exact Models.alt op (first.seq tail) Models.skip

private theorem required_chain (h : Compiles w a body) (n lo : Nat) (hi : Option Nat)
    (rest : StateM Prog Nat) (suffixOK : Builds rest
      (fun p k => Models p w (a.between lo hi) k next)) :
    Builds (do chain body n (← rest))
      (fun p k => Models p w (a.between (lo + n) (hi.map (· + n))) k next) := by
  induction n with
  | zero =>
    rw [show hi.map (· + 0) = hi by cases hi <;> rfl]
    exact Builds.bind suffixOK fun k => Builds.ret k fun _ m => m
  | succ n ih =>
    have eq : hi.map (· + (n+1)) = (hi.map (· + n)).map Nat.succ := by cases hi <;> rfl
    rw [eq, show lo + (n+1) = lo + n + 1 by rfl, Span.succBound]
    simp only [chain, ← bind_assoc]
    exact Builds.bind ih fun k => (h k).map fun _ _ first tail => first.seq tail

private theorem loop_correct (h : Compiles w a body) (positive : Bool) (next : Nat) :
    Builds (loop body positive next)
      (fun p k => Models p w (a.between positive.toNat none) k next) := by
  intro start
  let pc := start.size
  let arg := start.push (.split 0 0)
  let entry := (body pc arg).1
  let out := (body pc arg).2
  let op := Inst.split entry next
  obtain ⟨size, keep, spec⟩ := h pc arg
  have valid : pc < out.size := by simpa [arg, pc, out, Nat.succ_le_iff] using size
  change start.size ≤ (out.setIfInBounds pc op).size ∧ Region 0 start (out.setIfInBounds pc op) ∧
    ∀ p, Region pc (out.setIfInBounds pc op) p →
       Models p w (a.between positive.toNat none) (if positive then entry else pc) next
  refine ⟨by rw [Array.size_setIfInBounds]; exact Nat.le_of_lt valid, ?_, fun p stable => ?_⟩
  · intro i lo hi
    rw [Array.getElem?_setIfInBounds_ne (Nat.ne_of_gt hi)]
    exact (keep i lo (by simp [arg]; omega)).trans (by simp [arg,Array.getElem?_push,Nat.ne_of_lt hi])
  · have slot : p[pc]? = some op := by
      rw [stable _ (Nat.le_refl _) (by simpa using valid)]
      simp [valid]
    have frag : Models p w a entry pc := spec p fun i lo hi => by
      have gt : pc < i := by simpa [pc,arg, Nat.succ_le_iff] using lo
      rw [stable _ (Nat.le_of_lt gt) (by simpa using hi),
        Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt gt)]
    have star := Models.star slot frag
    cases positive
    · exact star
    · rw [show true.toNat = 0+1 by rfl, ← show (none : Option Nat).map Nat.succ = none by rfl,
        Span.succBound]
      exact frag.seq star

private theorem repeat_correct (h : Compiles w a body) (lo : Nat) (hi : Option Nat) :
    Compiles w (a.between lo hi) (repeatCode body lo hi) := by
  intro next
  cases hi with
  | some upper =>
    rw [repeatCode]
    split
    · rename_i bad
      refine Builds.instruction _ fun p pc op => ?_
      have dead : a.between lo (some upper) = Span.read w (fun _ => False) := by
        funext i j
        apply propext
        simp [Span.between, Span.read]
        omega
      rw [dead]
      exact Models.read op (by simp)
    · rename_i le
      simpa only [pure_bind, Nat.zero_add, Option.map_some, Nat.sub_add_cancel (Nat.le_of_not_gt le)] using
        required_chain h lo 0 (some (upper-lo)) _ (optional_chain h (upper-lo) next)
  | none =>
    cases lo with
    | zero => exact loop_correct h false next
    | succ lo =>
      rw [repeatCode]
      simpa only [Bool.toNat_true, Nat.add_comm 1, Option.map_none] using
        required_chain h lo _ _ _ (loop_correct h true next)

private theorem node_correct (w : List Char) (a : Ast) :
    Compiles w (Matches w a) (compileNode a) := by
  induction a <;> intro next <;> rw [compileNode, Matches]
  case epsilon => exact Builds.ret next fun _ => Models.skip
  case literal => exact Builds.instruction _ fun _ _ op => Models.read op (by simp)
  case char => exact Builds.instruction _ fun _ _ op => Models.read op (by simp)
  case bracket => exact Builds.instruction _ fun _ _ op => Models.read op (by simp [Ranges.test])
  case assertStart => exact Builds.instruction _ fun _ _ op => Models.assertAt (.inl ⟨op,rfl⟩)
  case assertEnd => exact Builds.instruction _ fun _ _ op => Models.assertAt (.inr ⟨op,rfl⟩)
  case concat l r =>
    exact Builds.bind (r next) fun k => (l k).map fun _ _ first tail => first.seq tail
  case alt l r =>
    exact Builds.bind (l next) fun _ => Builds.bind (r next) fun _ =>
      Builds.instruction _ fun _ _ op right left => Models.alt op left right
  case repeatCount ih => exact repeat_correct ih _ _ next
  case group ih => exact ih next
  case capture ih => exact ih next

theorem compileAst_correct (a : Ast) (w : List Char) (i : Nat) :
    Accept (compileAst a).1 w (compileAst a).2 i ↔ ∃ j, Matches w a i j := by
  obtain ⟨_, keep, spec⟩ := node_correct w a 0 #[.done]
  have model : Models (compileAst a).1 w (Matches w a) (compileAst a).2 0 :=
    spec _ (fun _ _ _ => rfl)
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨j, _, _, m, _⟩ := model.forward run
    exact ⟨j,m⟩
  · rintro ⟨j,m⟩
    exact model.backward m ⟨0, .done (keep 0 (Nat.zero_le _) (by decide))⟩

end Cel.Regex
