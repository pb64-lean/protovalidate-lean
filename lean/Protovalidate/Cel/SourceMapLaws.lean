module

public import Protovalidate.Cel.SourceCollectionLaws
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Cel.Source.Compiler

@[simp] theorem int32_widen_equal (a b : Int32) : a.toInt64 = b.toInt64 ↔ a = b := by
  simp [← Int64.toInt_inj, ← Int32.toInt_inj]

@[simp] theorem bounded_ofNat_equal (length : Nat) (value : Int64)
    (inRange : length < 9223372036854775808) :
    Int64.ofNat length = value ↔ (length : Int) = value.toInt := by
  rw [← Int64.toInt_inj, Int64.toInt_ofNat_of_lt inRange]

@[simp] theorem exists_projected_value {α β : Sort _} (domain : α → Prop)
    (project : α → β) (predicate : β → Prop) :
    (∃ actual, (∃ original, domain original ∧ project original = actual) ∧ predicate actual) ↔
      ∃ original, domain original ∧ predicate (project original) := by
  constructor
  · rintro ⟨_, ⟨original, selected, rfl⟩, accepted⟩
    exact ⟨original, selected, accepted⟩
  · rintro ⟨original, selected, accepted⟩
    exact ⟨project original, ⟨original, selected, rfl⟩, accepted⟩

@[simp] theorem exists_observed_value {α β : Sort _} (observe : α → β) (predicate : β → Prop) :
    (∃ actual, (∃ original, observe original = actual) ∧ predicate actual) ↔
      ∃ original, predicate (observe original) := by
  constructor
  · rintro ⟨_, ⟨original, rfl⟩, accepted⟩
    exact ⟨original, accepted⟩
  · rintro ⟨original, accepted⟩
    exact ⟨observe original, ⟨original, rfl⟩, accepted⟩

@[simp] theorem numeric_equal_signed (a b : Int64) :
    Cel.Numeric.equal (Cel.Numeric.ofInt64 a) (Cel.Numeric.ofInt64 b) = decide (a = b) := by
  simp [Cel.Numeric.equal, Cel.Numeric.compare, Cel.Numeric.comparisonNumbers,
    Cel.Numeric.number, Cel.Numeric.ofInt64, Cel.Numeric.Number.compare, Int.compare_eq_eq,
    Int64.toInt_inj]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_eq, Int64.toInt_inj]

@[simp] theorem numeric_equal_unsigned_signed (a : UInt64) (b : Int64) :
    Cel.Numeric.equal (Cel.Numeric.ofUInt64 a) (Cel.Numeric.ofInt64 b) = decide ((a.toNat : Int) = b.toInt) := by
  simp [Cel.Numeric.equal, Cel.Numeric.compare, Cel.Numeric.comparisonNumbers,
    Cel.Numeric.number, Cel.Numeric.ofUInt64, Cel.Numeric.ofInt64, Cel.Numeric.Number.compare,
    Int.compare_eq_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_eq]

@[simp] theorem numeric_equal_signed_unsigned (a : Int64) (b : UInt64) :
    Cel.Numeric.equal (Cel.Numeric.ofInt64 a) (Cel.Numeric.ofUInt64 b) = decide (a.toInt = (b.toNat : Int)) := by
  simp [Cel.Numeric.equal, Cel.Numeric.compare, Cel.Numeric.comparisonNumbers,
    Cel.Numeric.number, Cel.Numeric.ofUInt64, Cel.Numeric.ofInt64, Cel.Numeric.Number.compare,
    Int.compare_eq_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_eq]

instance : NumericView Int32 :=
  ⟨fun value => Cel.Numeric.ofInt64 value.toInt64, fun value => by
    simpa using Primitives.reflect_int32_widen value⟩

instance : NumericView UInt32 :=
  ⟨fun value => Cel.Numeric.ofUInt64 value.toUInt64, fun _ => rfl⟩

instance : NumericView Float32 :=
  ⟨fun value => Cel.Numeric.ofFloat value.toFloat, fun _ => rfl⟩

class MembershipEquality (native : Primitives.Native) (α β : Type) [Reflect α] [Reflect β] where
  compare : α → β → Bool
  correct : ∀ a b, Primitives.equal native (reflect a) (reflect b) = .ok (compare a b)

instance [Reflect α] (native : Primitives.Native) [ElementEquality native α] :
    MembershipEquality native α α where
  compare := ElementEquality.compare (native := native)
  correct := ElementEquality.correct (native := native)

instance (priority := low) [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    (native : Primitives.Native) : MembershipEquality native α β where
  compare a b := Cel.Numeric.equal (NumericView.value a) (NumericView.value b)
  correct a b := equal_from_apply native _ _ _ (numeric_equal native a b)

class Elements (collection : Type) (element : outParam Type)
    [Reflect collection] [Reflect element] where
  values : collection → List element
  correct : ∀ value, Source.elements (reflect value) = .ok ((values value).map reflect)

instance [Reflect α] : Elements (List α) α where
  values := id
  correct _ := rfl

instance [Reflect α] : Elements (Array α) α where
  values := Array.toList
  correct _ := rfl

instance [BEq α] [Hashable α] [Reflect α] [Reflect β] : Elements (Std.HashMap α β) α where
  values value := value.toList.map Prod.fst
  correct value := by simp [Source.elements, reflect, Reflect.reflect, List.map_map]

theorem keyEqual_reflect (native : Primitives.Native) [Reflect α] [ElementEquality native α]
    (a b : α) : keyEqual native (reflect a) (reflect b) =
      .ok (ElementEquality.compare (native := native) a b) := by
  change booleanValue (do pure (.boolean (← Primitives.equal native (reflect a) (reflect b)))) = _
  rw [ElementEquality.correct]
  rfl

theorem membership_keyEqual_reflect (native : Primitives.Native) [Reflect α] [Reflect β]
    [MembershipEquality native α β] (a : α) (b : β) :
    keyEqual native (reflect a) (reflect b) =
      .ok (MembershipEquality.compare (native := native) a b) := by
  change booleanValue (do pure (.boolean (← Primitives.equal native (reflect a) (reflect b)))) = _
  rw [MembershipEquality.correct]
  rfl

theorem any_keyEqual_reflect (native : Primitives.Native) [Reflect α] [Reflect β]
    [MembershipEquality native α β] (a : α) (values : List β) :
    (values.map reflect).anyM (keyEqual native (reflect a)) =
      .ok (values.any (MembershipEquality.compare (native := native) a)) := by
  induction values with
  | nil => simp [pure, Except.pure]
  | cons head tail ih =>
      simp only [List.map_cons, List.anyM_cons, membership_keyEqual_reflect, ih, List.any_cons,
        bind, Except.bind, pure, Except.pure]
      cases MembershipEquality.compare (native := native) a head <;> simp

theorem membership_represents (native : Primitives.Native) [Reflect α] [Reflect β] [Reflect γ]
    [Elements β γ] [MembershipEquality native α γ] (item : α) (collection : β) :
    RepresentsValue (some ((Elements.values collection).any
      (MembershipEquality.compare (native := native) item)))
      (Source.membership native (reflect item) (reflect collection)) := by
  simp only [Source.membership, Elements.correct, bind, Except.bind]
  rw [any_keyEqual_reflect]
  exact RepresentsValue.some _

def membership [Reflect α] [Reflect β] [Reflect γ] [Elements β γ] [MembershipEquality native α γ]
    (item : ValueCertificate native environment fuel itemSource α)
    (collection : ValueCertificate native environment fuel collectionSource β)
    (name : String) (recognized : name = "@in" ∨ name = "_in_") :
    ValueCertificate native environment (fuel + 1)
      (.call name none [itemSource, collectionSource]) Bool where
  value := item.value.bind fun item => collection.value.bind fun collection =>
    some ((Elements.values collection).any (MembershipEquality.compare (native := native) item))
  correct := by
    rcases recognized with rfl | rfl <;>
      exact item.correct.bind _ _ fun item =>
        collection.correct.bind _ _ fun collection => membership_represents native item collection

theorem mapLookup_represents (native : Primitives.Native) [BEq α] [Reflect α] [Reflect β]
    (equal : ∀ a b : α, keyEqual native (reflect a) (reflect b) = .ok (b == a))
    (key : α) (entries : List (α × β)) :
    RepresentsValue ((entries.find? fun entry => entry.1 == key).map Prod.snd)
      (mapLookup native (reflect key) (entries.map fun (a, b) => (reflect a, reflect b))) := by
  induction entries with
  | nil => exact RepresentsValue.error _
  | cons entry entries ih =>
      simp only [List.map_cons, mapLookup, equal, List.find?_cons, bind, Except.bind]
      cases same : entry.1 == key with
      | false => simpa [same] using ih
      | true => simpa [same, pure, Except.pure] using RepresentsValue.some entry.2

theorem hashMap_find_value [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (value : Std.HashMap α β) (key : α) :
    (value.toList.find? fun entry => entry.1 == key).map Prod.snd = value[key]? := by
  cases observed : value.toList.find? (fun entry => entry.1 == key) with
  | none =>
      have absent := Std.HashMap.find?_toList_eq_none_iff_not_mem.mp observed
      simp [Std.HashMap.getElem?_eq_none absent]
  | some entry =>
      have found := Std.HashMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.mp observed
      simp [found.2]

class KeyEquality (native : Primitives.Native) (α : Type) [BEq α] [Reflect α] : Prop where
  correct : ∀ a b : α, keyEqual native (reflect a) (reflect b) = .ok (b == a)

instance (native : Primitives.Native) : KeyEquality native String where
  correct a b := by rw [keyEqual_reflect]; simp [ElementEquality.compare, BEq.comm]

instance (native : Primitives.Native) : KeyEquality native Int64 where
  correct a b := by
    rw [keyEqual_reflect]
    change Except.ok (decide (a = b)) = Except.ok (b == a)
    apply congrArg Except.ok
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact eq_comm

instance (native : Primitives.Native) : KeyEquality native UInt64 where
  correct a b := by
    rw [keyEqual_reflect]
    change Except.ok (decide (a = b)) = Except.ok (b == a)
    apply congrArg Except.ok
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact eq_comm

instance (native : Primitives.Native) : KeyEquality native Bool where
  correct a b := by rw [keyEqual_reflect]; simp [ElementEquality.compare, BEq.comm]

theorem hashMap_index_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] (value : Std.HashMap α β) (key : α) :
    RepresentsValue (value[key]?) (Source.index native (reflect value) (reflect key)) := by
  rw [← hashMap_find_value]
  exact mapLookup_represents native (KeyEquality.correct (native := native)) key value.toList

instance (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] : Index native (Std.HashMap α β) α β where
  run value key := value[key]?
  correct := hashMap_index_represents native

def mapSelect [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (Std.HashMap String α))
    (name : String) :
    ValueCertificate native environment (fuel + 1) (.select receiverSource name false) α where
  value := receiver.value.bind fun value => value[name]?
  correct := receiver.correct.bind _ _ fun value => hashMap_index_represents native value name

theorem hashMap_has_represents (native : Primitives.Native) {α : Type} [Reflect α]
    (value : Std.HashMap String α) (name : String) :
    RepresentsValue (some (value[name]?).isSome) (Source.select native (reflect value) name true) := by
  have observed := membership_represents native name value
  have anyMap {α β : Type} (values : List α) (f : α → β) (p : β → Except Fault Bool) :
      (values.map f).anyM p = values.anyM (fun value => p (f value)) := by
    induction values with
    | nil => simp
    | cons head tail ih => simp only [List.map_cons, List.anyM_cons, ih]
  have sourceSame : Source.membership native (reflect name) (reflect value) =
      Source.select native (reflect value) name true := by
    simp [Source.membership, Source.select, Source.elements, reflect, Reflect.reflect,
      List.map_map, anyMap, bind, Except.bind]
  rw [sourceSame] at observed
  have same : (value[name]?).isSome =
      (Elements.values value).any (ElementEquality.compare (native := native) name) := by
    rw [← hashMap_find_value]
    simp only [Elements.values, ElementEquality.compare, Option.isSome_map,
      List.isSome_find?, List.any_map]
    congr 1
    funext entry
    exact BEq.comm
  rw [same]
  exact observed

def mapHas [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (Std.HashMap String α))
    (name : String) :
    ValueCertificate native environment (fuel + 1)
      (.call "has" none [.select receiverSource name false]) Bool where
  value := receiver.value.bind fun value => some (value[name]?).isSome
  correct := receiver.correct.bind _ _ fun value => hashMap_has_represents native value name

def all [Reflect α] [Reflect β] [Elements β α]
    (receiver : ValueCertificate native environment fuel receiverSource β)
    (name : String) (body : Expr)
    (element : ∀ value : α,
      BooleanCertificate native (environment.bind name (reflect value)) fuel body) :
    BooleanCertificate native environment (fuel + 1)
      (.call "all" (some receiverSource) [.ident name, body]) where
  predicates := match receiver.value with
    | none => .error
    | some collection => .all (Elements.values collection) fun value => (element value).predicates
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind, booleanResult,
        Cel.Semantics.BooleanPredicates.error_represents]
    | some collection =>
      have successful := receiver.correct.observed observed
      simp [eval, primitive?, successful, Elements.correct, bind, Except.bind,
        List.map_map, Function.comp_def, booleanResult_fromBoolean]
      exact Cel.Semantics.BooleanPredicates.all_represents (Elements.values collection) _ _
        (fun value _ => (element value).correct)
  typed := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind]
    | some collection =>
      have successful := receiver.correct.observed observed
      simp [eval, primitive?, successful, Elements.correct, bind, Except.bind,
        List.map_map, Function.comp_def]
      simpa using fromBoolean_typed (Cel.Semantics.BooleanResult.all
        ((Elements.values collection).map fun value =>
          booleanResult (eval native fuel (environment.bind name (reflect value)) body)))

def «exists» [Reflect α] [Reflect β] [Elements β α]
    (receiver : ValueCertificate native environment fuel receiverSource β)
    (name : String) (body : Expr)
    (element : ∀ value : α,
      BooleanCertificate native (environment.bind name (reflect value)) fuel body) :
    BooleanCertificate native environment (fuel + 1)
      (.call "exists" (some receiverSource) [.ident name, body]) where
  predicates := match receiver.value with
    | none => .error
    | some collection => .any (Elements.values collection) fun value => (element value).predicates
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind, booleanResult,
        Cel.Semantics.BooleanPredicates.error_represents]
    | some collection =>
      have successful := receiver.correct.observed observed
      simp [eval, primitive?, successful, Elements.correct, bind, Except.bind,
        List.map_map, Function.comp_def, booleanResult_fromBoolean]
      exact Cel.Semantics.BooleanPredicates.any_represents (Elements.values collection) _ _
        (fun value _ => (element value).correct)
  typed := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind]
    | some collection =>
      have successful := receiver.correct.observed observed
      simp [eval, primitive?, successful, Elements.correct, bind, Except.bind,
        List.map_map, Function.comp_def]
      simpa using fromBoolean_typed (Cel.Semantics.BooleanResult.any
        ((Elements.values collection).map fun value =>
          booleanResult (eval native fuel (environment.bind name (reflect value)) body)))

end Cel.Source.Compiler
