module

public import Protovalidate.Cel.SourceMapLaws
import all Init.Data.List.Control

@[expose] public section

namespace Cel.Source.Compiler

/-- A source map retains its entry order, while keyed observations are
invariant under permutation of the native map's unique entries. -/
structure MapObservation [BEq α] [Hashable α] (value : Std.HashMap α β) where
  entries : List (α × β)
  permutation : entries.Perm value.toList

def MapObservation.direct [BEq α] [Hashable α] (value : Std.HashMap α β) :
    MapObservation value := ⟨value.toList, .refl _⟩

theorem MapObservation.length [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {value : Std.HashMap α β} (observation : MapObservation value) :
    observation.entries.length = value.size :=
  observation.permutation.length_eq.trans Std.HashMap.length_toList

theorem MapObservation.lookup [BEq α] [Hashable α] [LawfulBEq α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : α) :
    (observation.entries.find? fun entry => entry.1 == key).map Prod.snd = value[key]? := by
  cases found : observation.entries.find? (fun entry => entry.1 == key) with
  | none =>
      have absent := List.find?_eq_none.mp found
      cases actual : value[key]? with
      | none => rfl
      | some contents =>
          have member := observation.permutation.mem_iff.mpr
            (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr actual)
          have impossible := absent (key, contents) member
          simp at impossible
  | some entry =>
      have member := observation.permutation.mem_iff.mp (List.mem_of_find?_eq_some found)
      have same : entry.1 = key := by simpa using List.find?_some found
      have actual := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member
      rw [same] at actual
      exact actual.symm

theorem MapObservation.index_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [LawfulBEq α] [Reflect α] [Reflect β] [KeyEquality native α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : α) :
    RepresentsValue (value[key]?) (Source.index native
      (.map (observation.entries.map fun (key, contents) => (reflect key, reflect contents)))
      (reflect key)) := by
  change RepresentsValue _ (mapIndex native (reflect key) _)
  rw [← observation.lookup key, KeyEquality.direct]
  exact mapLookup_represents native (KeyEquality.correct (native := native)) key observation.entries

theorem MapObservation.membership_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [Reflect α] [Reflect β] [Reflect γ] [MapProbe native γ α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : γ) :
    RepresentsValue (some ((value.toList.map Prod.fst).any (MapProbe.matchesKey (native := native) key)))
      (Source.membership native (reflect key)
        (.map (observation.entries.map fun (key, contents) => (reflect key, reflect contents)))) := by
  have same : (observation.entries.map Prod.fst).any (MapProbe.matchesKey (native := native) key) =
      (value.toList.map Prod.fst).any (MapProbe.matchesKey (native := native) key) :=
    (observation.permutation.map Prod.fst).any_eq
  rw [← same]
  generalize observation.entries = entries
  induction entries with
  | nil =>
    simp only [Source.membership, List.map_nil, mapIndex_nil, List.any_nil]
    exact RepresentsValue.some _
  | cons entry entries ih =>
    rcases entry with ⟨k, v⟩
    simp only [Source.membership, List.map_cons, MapProbe.step, List.any_cons] at ih ⊢
    cases MapProbe.matchesKey (native := native) key k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or]
    · exact ih
    · exact RepresentsValue.some _

/-- The floating-point probe works for every numeric key width. Its
comparison is derived from source indexing, including failed conversions. -/
theorem double_membership_represents (native : Primitives.Native)
    [BEq κ] [Hashable κ] [Reflect κ] [NumericView κ] [Reflect β]
    (key : Float) (m : Std.HashMap κ β) :
    RepresentsValue (some ((m.toList.map Prod.fst).any fun k =>
      Cel.Numeric.doubleKeyEqual key (NumericView.value k)))
      (Source.membership native (reflect key) (reflect m)) :=
  (MapObservation.direct m).membership_represents native key

def MapObservation.insert [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : α) (contents : β) :
    MapObservation (value.insert key contents) where
  entries := (key, contents) :: observation.entries.filter (fun entry => !(key == entry.1))
  permutation := by
    apply (List.Perm.cons (key, contents)
      (observation.permutation.filter (fun entry => !(key == entry.1)))).trans
    simpa using (Std.HashMap.toList_insert_perm (m := value) (k := key) (v := contents)).symm

theorem mapInsert_reflected (native : Primitives.Native)
    [BEq α] [EquivBEq α] [Reflect α] [Reflect β] [KeyEquality native α]
    (entries : List (α × β)) (key : α) (contents : β) :
    Source.mapInsert native (reflect key) (reflect contents)
      (entries.map fun (key, contents) => (reflect key, reflect contents)) =
      .ok (((key, contents) :: entries.filter (fun entry => !(key == entry.1))).map
        fun (key, contents) => (reflect key, reflect contents)) := by
  have filteredAux (entries acc : List (α × β)) :
      List.filterAuxM (fun entry => do return !(← keyEqual native (reflect key) entry.1))
        (entries.map fun (key, contents) => (reflect key, reflect contents))
        (acc.map fun (key, contents) => (reflect key, reflect contents)) =
      .ok (((entries.filter (fun entry => !(key == entry.1))).reverse ++ acc).map
        fun (key, contents) => (reflect key, reflect contents)) := by
    induction entries generalizing acc with
    | nil => simp [List.filterAuxM, pure, Except.pure]
    | cons entry entries ih =>
        simp only [List.map_cons, List.filterAuxM, KeyEquality.correct,
          bind, Except.bind, pure, Except.pure]
        cases same : key == entry.1 with
        | false =>
            simpa [BEq.comm, same, List.reverse_cons, List.append_assoc,
              bind, Except.bind, pure, Except.pure, Functor.map, Except.map] using ih (entry :: acc)
        | true =>
            simpa [BEq.comm, same, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] using ih acc
  have filtered :
      (entries.map fun (key, contents) => (reflect key, reflect contents)).filterM
        (fun entry => do return !(← keyEqual native (reflect key) entry.1)) =
      .ok ((entries.filter (fun entry => !(key == entry.1))).map
        fun (key, contents) => (reflect key, reflect contents)) := by
    have result := filteredAux entries []
    simp only [List.map_nil, List.append_nil] at result
    unfold List.filterM
    rw [result]
    simp [bind, Except.bind, pure, Except.pure, ← List.map_reverse]
  unfold Source.mapInsert
  rw [filtered]
  rfl

theorem MapObservation.insert_source (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] {value : Std.HashMap α β}
    (observation : MapObservation value) (key : α) (contents : β) :
    Source.mapInsert native (reflect key) (reflect contents)
      (observation.entries.map fun (key, contents) => (reflect key, reflect contents)) =
      .ok ((observation.insert key contents).entries.map
        fun (key, contents) => (reflect key, reflect contents)) :=
  mapInsert_reflected native observation.entries key contents

def MapObservation.insertMany [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {value : Std.HashMap α β} (observation : MapObservation value) (entries : List (α × β)) :
    MapObservation (entries.foldl (fun value entry => value.insert entry.1 entry.2) value) :=
  match entries with
  | [] => observation
  | (key, contents) :: entries => (observation.insert key contents).insertMany entries

def MapObservation.ofList [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (entries : List (α × β)) : MapObservation (Std.HashMap.ofList entries) :=
  let built := (MapObservation.direct (∅ : Std.HashMap α β)).insertMany entries
  ⟨built.entries, built.permutation.trans Std.HashMap.ofList_equiv_foldl.toList_perm.symm⟩

theorem MapObservation.insertMany_source (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] {value : Std.HashMap α β}
    (observation : MapObservation value) (entries : List (α × β)) :
    (entries.map fun (key, contents) => (reflect key, reflect contents)).foldlM
      (fun entries (key, contents) => Source.mapInsert native key contents entries)
      (observation.entries.map fun (key, contents) => (reflect key, reflect contents)) =
      .ok ((observation.insertMany entries).entries.map
        fun (key, contents) => (reflect key, reflect contents)) := by
  induction entries generalizing value with
  | nil => rfl
  | cons entry entries ih =>
      simp only [List.map_cons, List.foldlM_cons, observation.insert_source native,
        bind, Except.bind]
      simpa only [MapObservation.insertMany] using ih (observation.insert entry.1 entry.2)

theorem MapObservation.ofList_source (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] (entries : List (α × β)) :
    (entries.map fun (key, contents) => (reflect key, reflect contents)).foldlM
      (fun entries (key, contents) => Source.mapInsert native key contents entries) [] =
      .ok ((MapObservation.ofList entries).entries.map
        fun (key, contents) => (reflect key, reflect contents)) := by
  simpa [MapObservation.direct, MapObservation.ofList] using
    (MapObservation.direct (∅ : Std.HashMap α β)).insertMany_source native entries

def PartialObservation (observe : α → β) (value : Option α) (source : Except Fault β) : Prop :=
  source.toOption = value.map observe

theorem PartialObservation.bind {observe : α → β} {value : Option α}
    {source : Except Fault β} (first : PartialObservation observe value source)
    (next : α → Option γ) (meaning : β → Except Fault δ) (project : γ → δ)
    (preserves : ∀ value, PartialObservation project (next value) (meaning (observe value))) :
    PartialObservation project (value >>= next) (source >>= meaning) := by
  cases value with
  | none =>
      cases source <;> simp_all [PartialObservation, Bind.bind, Except.bind, Except.toOption]
  | some value =>
      cases source with
      | error error => simp [PartialObservation, Except.toOption] at first
      | ok observed =>
          have same : observed = observe value := by simpa [PartialObservation, Except.toOption] using first
          subst observed
          simpa [Bind.bind, Except.bind] using preserves value

theorem represents_partial [Reflect α] {value : Option α} {source : Result}
    (preserves : RepresentsValue value source) : PartialObservation reflect value source := by
  cases value with
  | none =>
      obtain ⟨error, rfl⟩ := preserves.failed
      rfl
  | some value => rw [preserves.observed rfl]; rfl

def evalPairs (native : Primitives.Native) (fuel : Nat) (environment : Environment)
    (sources : List (Expr × Expr)) : Except Fault (List (Value × Value)) :=
  sources.mapM fun (key, contents) => do
    pure (← eval native fuel environment key, ← eval native fuel environment contents)

theorem eval_map (native : Primitives.Native) (fuel : Nat) (environment : Environment)
    (sources : List (Expr × Expr)) :
    eval native (fuel + 1) environment (.map sources) = (do
      let pairs ← evalPairs native fuel environment sources
      let entries ← pairs.foldlM (fun entries (key, value) => mapInsert native key value entries) []
      pure (.map entries)) := rfl

structure PairSequenceCertificate (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (sources : List (Expr × Expr)) (α β : Type) [Reflect α] [Reflect β] where
  value : Option (List (α × β))
  correct : PartialObservation (fun entries => entries.map fun entry =>
      (reflect entry.1, reflect entry.2)) value
    (evalPairs native fuel environment sources)

def PairSequenceCertificate.nil [Reflect α] [Reflect β] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) :
    PairSequenceCertificate native environment fuel [] α β where
  value := some []
  correct := rfl

def PairSequenceCertificate.cons [Reflect α] [Reflect β]
    (key : ValueCertificate native environment fuel keySource α)
    (contents : ValueCertificate native environment fuel contentsSource β)
    (tail : PairSequenceCertificate native environment fuel sources α β) :
    PairSequenceCertificate native environment fuel ((keySource, contentsSource) :: sources) α β where
  value := do pure ((← key.value, ← contents.value) :: (← tail.value))
  correct := by
    simp only [evalPairs, List.mapM_cons, bind_assoc, pure_bind]
    apply (represents_partial key.correct).bind
    intro keyValue
    apply (represents_partial contents.correct).bind
    intro contentsValue
    apply tail.correct.bind
    intro rest
    rfl

structure ObservedMap (α β : Type) [BEq α] [Hashable α] where
  value : Std.HashMap α β
  observation : MapObservation value

instance [BEq α] [Hashable α] [Reflect α] [Reflect β] : Reflect (ObservedMap α β) where
  reflect value := .map (value.observation.entries.map fun entry => (reflect entry.1, reflect entry.2))

section
open Primitives

private theorem allM_of_map (xs : List α) (f : α → β) (p : β → Except Fault Bool) (q : α → Bool)
    (agree : ∀ x ∈ xs, p (f x) = .ok (q x)) : (xs.map f).allM p = .ok (xs.all q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at agree
    cases h : q x <;> simp [List.allM_cons, agree.1, ih agree.2, h, bind, Except.bind, pure, Except.pure]

private theorem mapM_of_map (xs : List α) (f : α → β) (p : β → Except Fault γ) (q : α → γ)
    (agree : ∀ x ∈ xs, p (f x) = .ok (q x)) : (xs.map f).mapM p = .ok (xs.map q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at agree
    simp [List.mapM_cons, agree.1, ih agree.2, bind, Except.bind, pure, Except.pure]

/-- Expose the key count and the matching value separately. Both
observations commute with permutations of the stored entries. -/
theorem mapMatches_expand (a : List (κ × α)) (b : List (ι × β))
    (keys : κ → ι → Bool) (values : α → β → Bool) :
    Cel.mapMatches a b keys values = a.all fun x =>
      b.countP (fun y => keys x.1 y.1) == 1 &&
      b.any (fun y => keys x.1 y.1 && values x.2 y.2) := by
  have one (l : List Bool) : (l == [true]) = (l.length == 1 && l.any id) := by
    match l with
    | [] | [_] | _::_::_ => simp
  simp only [Cel.mapMatches, one]
  congr 1
  funext x
  have len : (b.filterMap fun y => if keys x.1 y.1 then some (values x.2 y.2) else none).length =
      b.countP (fun y => keys x.1 y.1) := by
    induction b with
    | nil => rfl
    | cons y ys ih =>
      cases h : keys x.1 y.1 <;> simp [h, ih]
  rw [len,List.any_filterMap]
  congr 2
  funext y
  cases h : keys x.1 y.1 <;> simp

private theorem mapMatches_perm {xs xs' : List (κ × α)} {ys ys' : List (ι × β)}
    (px : xs.Perm xs') (py : ys.Perm ys') (keys : κ → ι → Bool) (values : α → β → Bool) :
    Cel.mapMatches xs ys keys values = Cel.mapMatches xs' ys' keys values := by
  simp only [mapMatches_expand, px.all_eq, py.countP_eq, py.any_eq]

private theorem mapMatches_correct [Reflect κ] [Reflect ι] [Reflect α] [Reflect β]
    (xs : List (κ × α)) (ys : List (ι × β)) (keyEq valueEq : Value → Value → Except Fault Bool)
    (keys : κ → ι → Bool) (values : α → β → Bool)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, keyEq (reflect x.1) (reflect y.1) = .ok (keys x.1 y.1) ∧
      valueEq (reflect x.2) (reflect y.2) = .ok (values x.2 y.2)) :
    Primitives.mapMatches (xs.map fun x => (reflect x.1, reflect x.2))
      (ys.map fun y => (reflect y.1, reflect y.2)) keyEq valueEq =
        .ok (Cel.mapMatches xs ys keys values) := by
  apply allM_of_map
  intro x hx
  have same := agree x hx
  rw [mapM_of_map _ _ _ (fun y => if keys x.1 y.1 then some (values x.2 y.2) else none)]
  · simp [bind, Except.bind, pure, Except.pure, List.filterMap_map, Function.comp_def]
  · intro y hy
    cases h : keys x.1 y.1 <;>
      simp [bind, Except.bind, pure, Except.pure, (same y hy).1, (same y hy).2, h]

variable {native : Native} [BEq κ] [Hashable κ] [EquivBEq κ] [LawfulHashable κ]
  [BEq ι] [Hashable ι] [EquivBEq ι] [LawfulHashable ι]
  [Reflect κ] [Reflect ι] [Reflect α] [Reflect β]
  [RecursiveEq native κ ι] [RecursiveEq native α β]

/-- Each reflected entry consumes one level of fuel. Entry order is immaterial
to both directions of the unique-key search, even when the key or value types differ. -/
theorem mapEqWith_correct (n : Nat) (a : ObservedMap κ α) (b : ObservedMap ι β)
    (bound : depth (reflect a) ≤ n) :
    equalAt native n (reflect a) (reflect b) = .ok (Cel.mapEqWith a.value b.value
      (RecursiveEq.compare (native := native)) (RecursiveEq.compare (native := native))) := by
  simp only [reflect, Reflect.reflect, depth] at bound
  cases n with
  | zero => omega
  | succ n =>
    simp only [reflect, Reflect.reflect, equalAt, comparisonNumbers?, numericValue?, List.length_map,
      a.observation.length, b.observation.length, Cel.mapEqWith]
    by_cases size : a.value.size = b.value.size
    · simp only [size, bne_self_eq_false, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have agree (x : κ × α) (hx : x ∈ a.observation.entries) (y : ι × β) (_ : y ∈ b.observation.entries) :
          equalAt native n (reflect x.1) (reflect y.1) = .ok (RecursiveEq.compare (native := native) x.1 y.1) ∧
          equalAt native n (reflect x.2) (reflect y.2) = .ok (RecursiveEq.compare (native := native) x.2 y.2) := by
        have small : max (depth (reflect x.1)) (depth (reflect x.2)) ≤ n := by
          have member : max (depth (reflect x.1)) (depth (reflect x.2)) ∈
              (a.observation.entries.map fun e => max (depth (reflect e.1)) (depth (reflect e.2))) :=
            List.mem_map_of_mem hx
          simp only [List.map_map, Function.comp_def] at bound
          simp only [reflect] at member ⊢
          rw [List.foldl_max_eq_max (List.ne_nil_of_mem member)] at bound
          have := List.le_max_of_mem member
          omega
        have key := RecursiveEq.correct (native := native) n x.1 y.1 (Nat.le_trans (Nat.le_max_left _ _) small)
        have value := RecursiveEq.correct (native := native) n x.2 y.2 (Nat.le_trans (Nat.le_max_right _ _) small)
        exact ⟨key, value⟩
      rw [← mapMatches_perm a.observation.permutation b.observation.permutation,
          ← mapMatches_perm b.observation.permutation a.observation.permutation]
      simp only [reflect] at agree
      erw [mapMatches_correct _ _ _ _ _ _ agree,
          mapMatches_correct _ _ _ (fun _ _ => .ok true) (flip (RecursiveEq.compare (native := native)))
            (fun _ _ => true) (fun y hy x hx => ⟨(agree x hx y hy).1, rfl⟩)]
      rfl
    · simp [size, pure, Except.pure]

instance : RecursiveEq native (ObservedMap κ α) (ObservedMap ι β) where
  compare a b := Cel.mapEqWith a.value b.value
    (RecursiveEq.compare (native := native)) (RecursiveEq.compare (native := native))
  correct := mapEqWith_correct

instance : Binary native .equal (ObservedMap κ α) (ObservedMap ι β) Bool where
  run a b := some (RecursiveEq.compare (native := native) a b)
  correct a b := by
    change RepresentsValue _ (do pure (.boolean (← equal native (reflect a) (reflect b))))
    rw [equal, RecursiveEq.correct _ a b (Nat.le_add_right _ _)]
    exact RepresentsValue.some _

end

/-- The empty literal carries the expected key and value types. Its reflection
has no entries, so comparison needs no equality law for the values. -/
inductive EmptyMap (α β : Type) where
  | empty

instance : Nonempty (EmptyMap α β) := ⟨.empty⟩

instance : Reflect (EmptyMap α β) where
  reflect _ := .map []

instance (native : Primitives.Native) [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [Reflect α] [Reflect β] : MembershipEquality native (ObservedMap α β) (EmptyMap α β) where
  compare m _ := m.value.size == 0
  correct m _ := by
    rw [← m.observation.length]
    simp only [reflect, Reflect.reflect, Primitives.equal, Primitives.depth]
    cases m.observation.entries
    · simp [Primitives.equalAt, Primitives.comparisonNumbers?, Primitives.numericValue?, Primitives.mapMatches, bind, Except.bind, pure, Except.pure]
    · rfl

private theorem mapMatches_same [BEq κ] [Hashable κ] [LawfulBEq κ]
    (a b : Std.HashMap κ α) (eq : α → α → Bool) :
    Cel.mapMatches a.toList b.toList (· == ·) eq = a.all (fun k v => b[k]?.any (eq v)) := by
  rw [mapMatches_expand, ← Std.HashMap.all_toList]
  congr 1
  funext ⟨k,v⟩
  have count : b.toList.countP (fun y => k == y.1) = b.keys.count k := by
    rw [← Std.HashMap.map_fst_toList_eq_keys, List.count_eq_countP, List.countP_map]
    simp only [Function.comp_def, BEq.comm (a := k)]
  apply Bool.eq_iff_iff.mpr
  simp [count, b.nodup_keys.count, List.any_eq_true, Option.any_eq_true,
    Std.HashMap.mem_toList_iff_getElem?_eq_some]
  grind [Std.HashMap.mem_iff_isSome_getElem?]

/-- On identical key types, the ordinary single lookup implements the
same comparison as the heterogeneous entry search. -/
@[simp] theorem mapEqWith_same [BEq κ] [Hashable κ] [LawfulBEq κ]
    (a b : Std.HashMap κ α) (eq : α → α → Bool) :
    Cel.mapEqWith a b (· == ·) eq = Cel.mapEqBy eq a b := by
  have symm : flip (· == · : κ → κ → Bool) = (· == ·) := by
    funext x y
    exact BEq.comm
  rw [Cel.mapEqWith, symm, mapMatches_same, mapMatches_same]
  have present (v : Option α) : v.any (fun _ => true) = v.isSome := by cases v <;> rfl
  simp only [Cel.mapEqBy, present, Std.HashMap.contains_eq_isSome_getElem?]

@[simp] theorem mapEqBy_empty [BEq α] [Hashable α] [LawfulBEq α]
    (eq : β → β → Bool) (m : Std.HashMap α β) :
    Cel.mapEqBy eq m ∅ = (m.size == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cel.mapEqBy, Std.HashMap.all_eq_true_iff_forall_mem_getElem,
    ← Std.HashMap.isEmpty_iff_forall_not_mem, Std.HashMap.isEmpty_eq_size_eq_zero]

/-- Native maps and literals differ only in the order of their source entries.
Use a common observation when a collection or conditional joins both carriers. -/
class AsObservedMap (ρ : Type) (α β : outParam Type) [BEq α] [Hashable α]
    [Reflect ρ] [Reflect α] [Reflect β] where
  observe : ρ → ObservedMap α β
  correct : ∀ value, reflect (observe value) = reflect value

instance [BEq α] [Hashable α] [Reflect α] [Reflect β] :
    AsObservedMap (Std.HashMap α β) α β where
  observe value := ⟨value, .direct value⟩
  correct _ := rfl

instance [BEq α] [Hashable α] [Reflect α] [Reflect β] :
    AsObservedMap (ObservedMap α β) α β where
  observe := id
  correct _ := rfl

def asObservedMap [BEq α] [Hashable α] [Reflect ρ] [Reflect α] [Reflect β]
    [AsObservedMap ρ α β] (receiver : ValueCertificate native environment fuel source ρ) :
    ValueCertificate native environment fuel source (ObservedMap α β) :=
  receiver.map AsObservedMap.observe AsObservedMap.correct

/-- A width projection preserves source order even when the underlying hash
map traverses the newly allocated buckets in a different order. -/
def ObservedMap.map [BEq α] [Hashable α] (m : ObservedMap α β) (f : α → β → γ) :
    ObservedMap α γ where
  value := m.value.map f
  observation := {
    entries := m.observation.entries.map fun p => (p.1, f p.1 p.2)
    permutation := (m.observation.permutation.map _).trans Std.HashMap.toList_map.symm
  }

/-- Widened protobuf keys remain distinct. Rebuilding the native hash map
therefore preserves all of the original source entries. -/
theorem perm_ofList_of_distinct [BEq α] [Hashable α] [LawfulBEq α]
    (entries : List (α × β)) (distinct : entries.Pairwise (fun a b => (a.1 == b.1) = false)) :
    entries.Perm (Std.HashMap.ofList entries).toList := by
  have nodup {xs : List (α × β)} (h : xs.Pairwise (fun a b => (a.1 == b.1) = false)) :
      xs.Nodup := h.imp (fun h eq => by subst eq; simp at h)
  apply (List.perm_ext_iff_of_nodup (nodup distinct) (nodup Std.HashMap.distinct_keys_toList)).mpr
  rintro ⟨key, value⟩
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · exact Std.HashMap.getElem?_ofList_of_mem (by simp) distinct
  · intro found
    have member : key ∈ Std.HashMap.ofList entries :=
      Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [found])
    simp only [Std.HashMap.mem_ofList, List.contains_iff_mem, List.mem_map] at member
    obtain ⟨⟨_, contents⟩, mem, rfl⟩ := member
    rw [Std.HashMap.getElem?_ofList_of_mem (by simp) distinct mem] at found
    cases found
    exact mem

def ObservedMap.rekey [BEq α] [Hashable α] [LawfulBEq α]
    [BEq γ] [Hashable γ] [LawfulBEq γ] (m : ObservedMap α β)
    (key : α → γ) (contents : β → δ) (injective : Function.Injective key) :
    ObservedMap γ δ where
  value := Std.HashMap.ofList (m.value.toList.map fun p => (key p.1, contents p.2))
  observation := {
    entries := m.observation.entries.map fun p => (key p.1, contents p.2)
    permutation := by
      apply (m.observation.permutation.map _).trans
      apply perm_ofList_of_distinct
      rw [List.pairwise_map]
      apply Std.HashMap.distinct_keys_toList.imp
      intro a b different
      simpa [injective.eq_iff] using different
  }

instance [BEq α] [Hashable α] [Reflect α] [Reflect β] : Elements (ObservedMap α β) α where
  values value := value.observation.entries.map Prod.fst
  correct value := by simp [Source.elements, reflect, Reflect.reflect, List.map_map]

@[simp] theorem MapObservation.mem_keys [BEq α] [Hashable α] [LawfulBEq α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : α) :
    key ∈ observation.entries.map Prod.fst ↔ key ∈ value := by
  rw [(observation.permutation.map Prod.fst).mem_iff]
  simp

def ObservedMap.ofList [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (entries : List (α × β)) : ObservedMap α β :=
  ⟨Std.HashMap.ofList entries, MapObservation.ofList entries⟩

def emptyMap [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    (item : ValueCertificate native environment fuel source (ObservedMap α β))
    (empty : item.value = some (.ofList [])) :
    ValueCertificate native environment fuel source (EmptyMap α β) where
  value := some .empty
  correct := by
    rw [item.correct.observed empty]
    simpa [reflect, Reflect.reflect, ObservedMap.ofList, MapObservation.ofList,
      MapObservation.insertMany, MapObservation.direct] using
      RepresentsValue.some (EmptyMap.empty : EmptyMap α β)

@[simp] theorem ObservedMap.ofList_value [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (entries : List (α × β)) : (ObservedMap.ofList entries).value = Std.HashMap.ofList entries := rfl

def PairSequenceCertificate.finish [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [Reflect α] [Reflect β] [KeyEquality native α]
    (entries : PairSequenceCertificate native environment fuel sources α β) :
    ValueCertificate native environment (fuel + 1) (.map sources) (ObservedMap α β) where
  value := entries.value.map ObservedMap.ofList
  correct := by
    rw [eval_map]
    cases value : entries.value with
    | none =>
        have failed := entries.correct
        simp only [PartialObservation, value, Option.map_none] at failed
        cases evaluated : evalPairs native fuel environment sources with
        | error error =>
            simp only [Bind.bind, Except.bind, Option.map_none]
            exact RepresentsValue.error _
        | ok values => simp [evaluated, Except.toOption] at failed
    | some values =>
        have observed := entries.correct
        simp only [PartialObservation, value, Option.map_some] at observed
        cases evaluated : evalPairs native fuel environment sources with
        | error error => simp [evaluated, Except.toOption] at observed
        | ok sourceValues =>
            have same : sourceValues = values.map (fun entry => (reflect entry.1, reflect entry.2)) := by
              simpa [evaluated, Except.toOption] using observed
            subst sourceValues
            simp only [Bind.bind, Except.bind, MapObservation.ofList_source native,
              Option.map_some, pure, Except.pure]
            exact RepresentsValue.some _

instance (native : Primitives.Native) [BEq α] [Hashable α] [LawfulBEq α]
    [Reflect α] [Reflect β] [KeyEquality native α] : Index native (ObservedMap α β) α β where
  run receiver key := receiver.value[key]?
  correct receiver key := receiver.observation.index_represents native key

instance (native : Primitives.Native) [Reflect β] :
    Index native (ObservedMap UInt64 β) Int64 β where
  run receiver key := if Cel.toUIntOk key then receiver.value[Cel.toUInt key]? else none
  correct receiver key :=
    converted_map_index native receiver.observation.entries key (Cel.toUIntOk key) (Cel.toUInt key)
      (signed_key_unsigned native key) (Index.correct (native := native) receiver (Cel.toUInt key))

instance (native : Primitives.Native) [Reflect β] :
    Index native (ObservedMap Int64 β) UInt64 β where
  run receiver key := if Cel.toIntOk key then receiver.value[Cel.toInt key]? else none
  correct receiver key :=
    converted_map_index native receiver.observation.entries key (Cel.toIntOk key) (Cel.toInt key)
      (unsigned_key_signed native key) (Index.correct (native := native) receiver (Cel.toInt key))

instance (native : Primitives.Native) [Reflect β] :
    Index native (ObservedMap Int64 β) Float β where
  run receiver := Cel.lookupDoubleInt64? receiver.value
  correct receiver := double_map_index native receiver _ rfl

instance (native : Primitives.Native) [Reflect β] :
    Index native (ObservedMap UInt64 β) Float β where
  run receiver := Cel.lookupDoubleUInt64? receiver.value
  correct receiver := double_map_index native receiver _ rfl

instance (native : Primitives.Native) [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [Reflect α] [Reflect β] : Unary native .size (ObservedMap α β) Int64 where
  run receiver := if receiver.value.size < 9223372036854775808 then
    some (Int64.ofNat receiver.value.size) else none
  correct receiver := by
    change RepresentsValue _ (Primitives.signedResult
      (Cel.Semantics.Signed64.checked (receiver.observation.entries.map _).length))
    rw [List.length_map, receiver.observation.length, ← Cel.Semantics.Signed64.size_preserves]
    simpa only [apply_ite, Option.map_some, Option.map_none] using
      Primitives.signedResult_represents (if receiver.value.size < 9223372036854775808 then
        some (Int64.ofNat receiver.value.size) else none) .overflow

instance (native : Primitives.Native) [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [Reflect α] [Reflect β] : Unary native .size (Std.HashMap α β) Int64 where
  run receiver := if receiver.size < 9223372036854775808 then
    some (Int64.ofNat receiver.size) else none
  correct receiver := by
    change RepresentsValue _ (Primitives.signedResult
      (Cel.Semantics.Signed64.checked (receiver.toList.map _).length))
    rw [List.length_map, Std.HashMap.length_toList, ← Cel.Semantics.Signed64.size_preserves]
    simpa only [apply_ite, Option.map_some, Option.map_none] using
      Primitives.signedResult_represents (if receiver.size < 9223372036854775808 then
        some (Int64.ofNat receiver.size) else none) .overflow

def mapSelect [Reflect α] [Reflect ρ] [AsObservedMap ρ String α]
    (receiver : ValueCertificate native environment fuel receiverSource ρ)
    (name : String) :
    ValueCertificate native environment (fuel + 1) (.select receiverSource name false) α where
  value := (asObservedMap receiver).value.bind fun value => value.value[name]?
  correct := (asObservedMap receiver).correct.bind _ _ fun value =>
    value.observation.index_represents native name

theorem MapObservation.has_represents (native : Primitives.Native) {α : Type} [Reflect α]
    {value : Std.HashMap String α} (observation : MapObservation value) (name : String) :
    RepresentsValue (some (value[name]?).isSome) (Source.select native
      (.map (observation.entries.map fun entry => (reflect entry.1, reflect entry.2))) name true) := by
  have same : (value[name]?).isSome =
      (value.toList.map Prod.fst).any (MembershipEquality.compare (native := native) name) := by
    rw [← hashMap_find_value]
    simp only [MembershipEquality.compare, ElementEquality.compare, Option.isSome_map,
      List.isSome_find?, List.any_map]
    congr 1
    funext entry
    exact BEq.comm
  rw [same]
  exact observation.membership_represents native name

theorem hashMap_has_represents (native : Primitives.Native) {α : Type} [Reflect α]
    (value : Std.HashMap String α) (name : String) :
    RepresentsValue (some (value[name]?).isSome) (Source.select native (reflect value) name true) :=
  (MapObservation.direct value).has_represents native name

def mapHas [Reflect α] [Reflect ρ] [AsObservedMap ρ String α]
    (receiver : ValueCertificate native environment fuel receiverSource ρ)
    (name : String) :
    ValueCertificate native environment (fuel + 1)
      (.call "has" none [.select receiverSource name false]) Bool where
  value := (asObservedMap receiver).value.bind fun value => some (value.value[name]?).isSome
  correct := (asObservedMap receiver).correct.bind _ _ fun value =>
    value.observation.has_represents native name

def observedMapMembership [BEq α] [Hashable α] [Reflect α] [Reflect β] [Reflect γ]
    [MapProbe native γ α]
    (item : ValueCertificate native environment fuel itemSource γ)
    (receiver : ValueCertificate native environment fuel receiverSource (ObservedMap α β))
    (name : String) (recognized : name = "@in" ∨ name = "_in_") :
    ValueCertificate native environment (fuel + 1)
      (.call name none [itemSource, receiverSource]) Bool where
  value := do
    let key ← item.value
    let receiver ← receiver.value
    pure ((receiver.value.toList.map Prod.fst).any (MapProbe.matchesKey (native := native) key))
  correct := by
    rcases recognized with rfl | rfl <;>
      simp only [eval, primitive?] <;>
      exact item.correct.bind _ _ (fun key => receiver.correct.bind _ _
        (fun receiver => receiver.observation.membership_represents native key))

end Cel.Source.Compiler
