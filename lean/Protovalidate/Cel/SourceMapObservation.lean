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
  rw [← observation.lookup key]
  exact mapLookup_represents native (KeyEquality.correct (native := native)) key observation.entries

theorem MapObservation.membership_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [Reflect α] [Reflect β] [Reflect γ] [MembershipEquality native γ α]
    {value : Std.HashMap α β} (observation : MapObservation value) (key : γ) :
    RepresentsValue (some ((value.toList.map Prod.fst).any (MembershipEquality.compare (native := native) key)))
      (Source.membership native (reflect key)
        (.map (observation.entries.map fun (key, contents) => (reflect key, reflect contents)))) := by
  have same : (observation.entries.map Prod.fst).any (MembershipEquality.compare (native := native) key) =
      (value.toList.map Prod.fst).any (MembershipEquality.compare (native := native) key) :=
    (observation.permutation.map Prod.fst).any_eq
  simp only [Source.membership, Source.elements, List.map_map, Function.comp_def,
    bind, Except.bind]
  have reflectedKeys : observation.entries.map (fun entry => reflect entry.1) =
      (observation.entries.map Prod.fst).map reflect := by simp [List.map_map]
  rw [reflectedKeys, any_keyEqual_reflect, same]
  exact RepresentsValue.some _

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

instance (native : Primitives.Native) [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    [Reflect α] [Reflect β] : Unary native .size (ObservedMap α β) Int64 where
  run receiver := if receiver.value.size < 9223372036854775808 then
    some (Int64.ofNat receiver.value.size) else none
  correct receiver := by
    change RepresentsValue _ (Primitives.signedResult
      (Cel.Semantics.Signed64.checked (receiver.observation.entries.map
        fun entry => (reflect entry.1, reflect entry.2)).length))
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
      (Cel.Semantics.Signed64.checked (receiver.toList.map
        fun entry => (reflect entry.1, reflect entry.2)).length))
    rw [List.length_map, Std.HashMap.length_toList, ← Cel.Semantics.Signed64.size_preserves]
    simpa only [apply_ite, Option.map_some, Option.map_none] using
      Primitives.signedResult_represents (if receiver.size < 9223372036854775808 then
        some (Int64.ofNat receiver.size) else none) .overflow

def observedMapMembership [BEq α] [Hashable α] [Reflect α] [Reflect β] [Reflect γ]
    [MembershipEquality native γ α]
    (item : ValueCertificate native environment fuel itemSource γ)
    (receiver : ValueCertificate native environment fuel receiverSource (ObservedMap α β))
    (name : String) (recognized : name = "@in" ∨ name = "_in_") :
    ValueCertificate native environment (fuel + 1)
      (.call name none [itemSource, receiverSource]) Bool where
  value := do
    let key ← item.value
    let receiver ← receiver.value
    pure ((receiver.value.toList.map Prod.fst).any (MembershipEquality.compare (native := native) key))
  correct := by
    rcases recognized with rfl | rfl <;>
      simp only [eval, primitive?] <;>
      exact item.correct.bind _ _ (fun key => receiver.correct.bind _ _
        (fun receiver => receiver.observation.membership_represents native key))

end Cel.Source.Compiler
