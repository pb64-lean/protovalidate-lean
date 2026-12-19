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

@[simp] theorem numeric_equal_unsigned (a b : UInt64) :
    Cel.Numeric.equal (Cel.Numeric.ofUInt64 a) (Cel.Numeric.ofUInt64 b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cel.Numeric.equal, Cel.Numeric.compare, Cel.Numeric.comparisonNumbers,
    Cel.Numeric.number, Cel.Numeric.ofUInt64, Cel.Numeric.Number.compare]
  rw [Int.ofNat_inj, UInt64.toNat_inj]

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

section
open Primitives

/-- Relate heterogeneous representations at every depth allowed by the
reflected value. Descending through a list consumes one unit of fuel. -/
class RecursiveEq (native : Native) (α β : Type) [Reflect α] [Reflect β] where
  compare : α → β → Bool
  correct : ∀ (n : Nat) (a : α) (b : β), depth (reflect a) ≤ n →
    equalAt native n (reflect a) (reflect b) = .ok (compare a b)

instance (native : Native) [Reflect α] [Reflect β] [NumericView α] [NumericView β] :
    RecursiveEq native α β where
  compare a b := Cel.Numeric.equal (NumericView.value a) (NumericView.value b)
  correct n a b h := by
    rw [← NumericView.preserves a, numeric_depth] at h
    cases n with
    | zero => contradiction
    | succ n =>
      rw [← NumericView.preserves a, ← NumericView.preserves b]
      simp only [equalAt, comparisonNumbers_reflect, equal_ofNumeric, Cel.Numeric.equal, Cel.Numeric.compare]

-- After widening protobuf floats, nested lists use the same IEEE comparison
-- as scalar membership. In particular, NaN does not equal itself.
instance (native : Native) [Floating native] : RecursiveEq native Float Float where
  compare := Cel.floatEq
  correct n a b h := by
    rw [← NumericView.preserves a, numeric_depth] at h
    cases n
    · contradiction
    · rw [← (Floating.ieee (native := native)).equal]
      rfl

instance (native : Native) : RecursiveEq native String String where
  compare := (· == ·)
  correct n _ _ h := by
    cases n
    · simp [depth, reflect, Reflect.reflect] at h
    · rfl

-- Compare a null with the reflected element directly. The other list
-- can keep its own storage type, for example when it contains map keys.
instance (native : Native) [Reflect α] : RecursiveEq native NullValue α where
  compare _ b := isNull (reflect b)
  correct n a b h := by
    cases n
    · simp [depth, reflect, Reflect.reflect] at h
    · exact (equalAt_null native _ (reflect b)).1

instance (native : Native) [Reflect α] : RecursiveEq native α NullValue where
  compare a _ := isNull (reflect a)
  correct n a b h := by
    cases n
    · generalize reflect a = v at h
      cases v <;> simp [depth] at h
    · exact (equalAt_null native _ (reflect a)).2

instance (native : Native) : RecursiveEq native Bool Bool where
  compare := (· == ·)
  correct n _ _ h := by
    cases n
    · simp [depth, reflect, Reflect.reflect] at h
    · rfl

instance (native : Native) : RecursiveEq native ByteArray ByteArray where
  compare := (· == ·)
  correct n a b h := by
    cases n
    · simp [depth, reflect, Reflect.reflect] at h
    · rw [bytes_beq_toList]
      rfl

def listCompare (xs : List α) (ys : List β) (cmp : α → β → Bool) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun p => cmp p.1 p.2)

instance (native : Native) [Reflect α] [Reflect β] [RecursiveEq native α β] :
    RecursiveEq native (List α) (List β) where
  compare xs ys := listCompare xs ys (RecursiveEq.compare (native := native))
  correct fuel xs ys bound := by
    change depth (.list (xs.map reflect)) ≤ fuel at bound
    rw [depth] at bound
    cases fuel with
    | zero => omega
    | succ n =>
      have below (x : α) (mem : x ∈ xs) : depth (reflect x) ≤ n := by
        have h : depth (reflect x) ∈ (xs.map reflect).map depth :=
          List.mem_map_of_mem (List.mem_map_of_mem mem)
        rw [List.foldl_max_eq_max (List.ne_nil_of_mem h)] at bound
        have := List.le_max_of_mem h
        omega
      change equalAt native (n+1) (.list (xs.map reflect)) (.list (ys.map reflect)) = _
      rw [equalAt]
      by_cases same : xs.length = ys.length
      · simp only [comparisonNumbers?, numericValue?, List.length_map, same, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, listCompare, beq_self_eq_true, Bool.true_and]
        change ((xs.map reflect).zip (ys.map reflect)).allM (fun p => equalAt native n p.1 p.2) = .ok _
        clear bound same
        induction xs generalizing ys with
        | nil => simp [pure, Except.pure]
        | cons x xs ih =>
          cases ys with
          | nil => simp [pure, Except.pure]
          | cons y ys =>
            simp only [List.forall_mem_cons] at below
            cases h : RecursiveEq.compare (native := native) x y <;>
              simp [RecursiveEq.correct n x y below.1, ih ys below.2, h,
                bind, Except.bind, pure, Except.pure]
      · simp [comparisonNumbers?, numericValue?, listCompare, same, pure, Except.pure]

-- Recursive equality has enough fuel for a membership comparison, even
-- when only one of the two carriers is the null singleton.
instance (priority := low) (native : Native) [Reflect α] [Reflect β] [RecursiveEq native α β] :
    MembershipEquality native α β where
  compare := RecursiveEq.compare (native := native)
  correct a b := RecursiveEq.correct _ a b (Nat.le_add_right _ _)

instance (priority := low) (native : Native) [Reflect α] [Reflect β] [RecursiveEq native α β] :
    Binary native .equal (List α) (List β) Bool where
  run xs ys := some (RecursiveEq.compare (native := native) xs ys)
  correct xs ys := by
    change RepresentsValue _ (do pure (.boolean (← equal native (reflect xs) (reflect ys))))
    rw [MembershipEquality.correct]
    exact RepresentsValue.some _

theorem isEqv_listCompare (xs ys : List α) (cmp : α → α → Bool) :
    xs.isEqv ys cmp = listCompare xs ys cmp := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listCompare]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listCompare]
    | cons y ys =>
      cases h : cmp x y <;> simp [List.isEqv, h, ih, listCompare]

theorem beq_listCompare [BEq α] (xs ys : List α) :
    (xs == ys) = listCompare xs ys (· == ·) :=
  Eq.trans List.beq_eq_isEqv (isEqv_listCompare xs ys _)

-- Move each projection into the comparator. Nested literals can then
-- compare their elements even when the two sides use different carriers.
theorem listCompare_map_left (xs : List α) (ys : List β) (f : α → γ) (cmp : γ → β → Bool) :
    listCompare (xs.map f) ys cmp = listCompare xs ys (fun x y => cmp (f x) y) := by
  simp only [listCompare, List.length_map, List.zip_map_left, List.all_map, Function.comp_def, Prod.map, id_eq]

theorem listCompare_map_right (xs : List α) (ys : List β) (f : β → γ) (cmp : α → γ → Bool) :
    listCompare xs (ys.map f) cmp = listCompare xs ys (fun x y => cmp x (f y)) := by
  simp only [listCompare, List.length_map, List.zip_map_right, List.all_map, Function.comp_def, Prod.map, id_eq]

theorem listCompare_cons_left (x : α) (xs : List α) (ys : List β) (cmp : α → β → Bool) :
    listCompare (x :: xs) ys cmp = (ys.head?.any (cmp x) && listCompare xs ys.tail cmp) := by
  cases ys <;> simp [listCompare, Bool.and_left_comm]

theorem listCompare_nil_left (ys : List β) (cmp : α → β → Bool) :
    listCompare [] ys cmp = ys.isEmpty := by
  cases ys <;> simp [listCompare]

end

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
    [AsList β γ] [MembershipEquality native α γ] (item : α) (collection : β) :
    RepresentsValue (some ((AsList.toList collection).any
      (MembershipEquality.compare (native := native) item)))
      (Source.membership native (reflect item) (reflect collection)) := by
  rw [← AsList.correct collection]
  simp only [Source.membership, reflect, Reflect.reflect]
  change RepresentsValue _ (do pure (.boolean (←
    ((AsList.toList collection).map reflect).anyM (keyEqual native (reflect item)))))
  rw [any_keyEqual_reflect]
  exact RepresentsValue.some _

theorem list_append_represents (native : Primitives.Native) [Reflect α] (xs ys : List α) :
    RepresentsValue (some (xs ++ ys)) (Primitives.apply native .add [reflect xs, reflect ys]) := by
  change RepresentsValue _ (.ok (.list (xs.map reflect ++ ys.map reflect)))
  rw [← List.map_append]
  exact RepresentsValue.some _

instance (native : Primitives.Native) [Reflect α] :
    Binary native .add (List α) (List α) (List α) where
  run xs ys := some (xs ++ ys)
  correct := list_append_represents native

theorem array_add_append (xs ys : Array α) : xs + ys = xs ++ ys := rfl

/-- A list receiver uses the same item-first CEL comparison as membership.
The certificate keeps the original receiver-call syntax. -/
theorem list_contains_represents (native : Primitives.Native) [Reflect α] [Reflect β]
    [MembershipEquality native β α] (xs : List α) (item : β) :
    RepresentsValue (some (xs.any (MembershipEquality.compare (native := native) item)))
      (Primitives.contains native (reflect xs) (reflect item)) := by
  have key : keyEqual native (reflect item) = Primitives.equal native (reflect item) := by
    funext y
    change booleanValue (do pure (.boolean (← Primitives.equal native (reflect item) y))) = _
    cases Primitives.equal native (reflect item) y <;> rfl
  have h := membership_represents native item xs
  change RepresentsValue _ (do pure (.boolean (← (xs.map reflect).anyM (keyEqual native (reflect item))))) at h
  rw [key] at h
  exact h

instance (native : Primitives.Native) [Reflect α] [Reflect β] [MembershipEquality native β α] :
    Binary native .contains (List α) β Bool where
  run xs item := some (xs.any (MembershipEquality.compare (native := native) item))
  correct := list_contains_represents native

def membership [Reflect α] [Reflect β] [Reflect γ] [AsList β γ] [MembershipEquality native α γ]
    (item : ValueCertificate native environment fuel itemSource α)
    (collection : ValueCertificate native environment fuel collectionSource β)
    (name : String) (recognized : name = "@in" ∨ name = "_in_") :
    ValueCertificate native environment (fuel + 1)
      (.call name none [itemSource, collectionSource]) Bool where
  value := item.value.bind fun item => collection.value.bind fun collection =>
    some ((AsList.toList collection).any (MembershipEquality.compare (native := native) item))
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
  direct : ∀ a : α, mapIndex native (reflect a) = mapLookup native (reflect a)

instance (native : Primitives.Native) : KeyEquality native String where
  direct _ := rfl
  correct a b := by rw [keyEqual_reflect]; simp [ElementEquality.compare, BEq.comm]

instance (native : Primitives.Native) : KeyEquality native Int64 where
  direct _ := rfl
  correct a b := by
    rw [keyEqual_reflect]
    change Except.ok (decide (a = b)) = Except.ok (b == a)
    apply congrArg Except.ok
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact eq_comm

instance (native : Primitives.Native) : KeyEquality native UInt64 where
  direct _ := rfl
  correct a b := by
    rw [keyEqual_reflect]
    change Except.ok (decide (a = b)) = Except.ok (b == a)
    apply congrArg Except.ok
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact eq_comm

instance (native : Primitives.Native) : KeyEquality native Bool where
  direct _ := rfl
  correct a b := by rw [keyEqual_reflect]; simp [ElementEquality.compare, BEq.comm]

/-- A key predicate witnesses exactly the step taken by source indexing.
In particular a floating query must be converted before testing a key. -/
class MapProbe (native : Primitives.Native) (ι κ : Type) [Reflect ι] [Reflect κ] where
  matchesKey : ι → κ → Bool
  step : ∀ i k v entries,
    mapIndex native (reflect i) ((reflect k, v) :: entries) =
      if matchesKey i k then .ok v else mapIndex native (reflect i) entries

theorem lookup_step (native : Primitives.Native) [Reflect ι] [Reflect κ]
    [MembershipEquality native ι κ] (i : ι) (k : κ) (v : Value) (entries : List (Value × Value)) :
    mapLookup native (reflect i) ((reflect k, v) :: entries) =
      if MembershipEquality.compare (native := native) i k then .ok v
      else mapLookup native (reflect i) entries := by
  simp only [mapLookup, membership_keyEqual_reflect, bind, Except.bind, pure, Except.pure]

instance (native : Primitives.Native) [BEq ι] [Reflect ι] [Reflect κ]
    [KeyEquality native ι] [MembershipEquality native ι κ] : MapProbe native ι κ where
  matchesKey := MembershipEquality.compare (native := native)
  step i k v entries := by
    rw [KeyEquality.direct]
    exact lookup_step native i k v entries

instance (native : Primitives.Native) [Reflect κ] : MapProbe native NullValue κ where
  matchesKey := MembershipEquality.compare (native := native)
  step := lookup_step native

instance (native : Primitives.Native) [Reflect κ] [NumericView κ] : MapProbe native Float κ where
  matchesKey i k := Cel.Numeric.doubleKeyEqual i (NumericView.value k)
  step i k v entries := by
    change mapIndex native (.double i.toBits) _ = if Cel.Numeric.doubleKeyEqual i (NumericView.value k)
      then .ok v else mapIndex native (.double i.toBits) _
    cases h : Cel.Numeric.doubleKey? i.toBits with
    | none => simp [mapIndex, Cel.Numeric.doubleKeyEqual, h]
    | some q =>
      simp only [mapIndex, Cel.Numeric.doubleKeyEqual, h]
      cases q with
      | inl key => exact lookup_step native key k v entries
      | inr key => exact lookup_step native key k v entries

theorem mapIndex_nil (native : Primitives.Native) (key : Value) :
    mapIndex native key [] = .error .missingValue := by
  cases key <;> first | rfl | (simp only [mapIndex]; split <;> rfl)

theorem hashMap_index_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] (value : Std.HashMap α β) (key : α) :
    RepresentsValue (value[key]?) (Source.index native (reflect value) (reflect key)) := by
  change RepresentsValue _ (mapIndex native (reflect key) _)
  rw [← hashMap_find_value, KeyEquality.direct]
  exact mapLookup_represents native (KeyEquality.correct (native := native)) key value.toList

instance (native : Primitives.Native)
    [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] [Reflect α] [Reflect β]
    [KeyEquality native α] : Index native (Std.HashMap α β) α β where
  run value key := value[key]?
  correct := hashMap_index_represents native

/-- Searching by a CEL key is equivalent to checking that it fits the
protobuf type and then searching the original map. -/
theorem checked_hashMap_index_represents (native : Primitives.Native)
    [BEq α] [Hashable α] [LawfulBEq α] [Reflect α] [Reflect β]
    [BEq γ] [LawfulBEq γ] [Reflect γ] [KeyEquality native γ]
    (widen : α → γ) (narrow : γ → α) (roundTrip : ∀ a, narrow (widen a) = a)
    (observed : ∀ a, reflect (widen a) = reflect a)
    (value : Std.HashMap α β) (key : γ) :
    RepresentsValue (if widen (narrow key) == key then value[narrow key]? else none)
      (Source.index native (reflect value) (reflect key)) := by
  change RepresentsValue _ (mapIndex native (reflect key) _)
  rw [KeyEquality.direct]
  have lookup := mapLookup_represents native (KeyEquality.correct (native := native)) key
    (value.toList.map fun (a, b) => (widen a, b))
  simp only [List.find?_map, List.map_map, Option.map_map, Function.comp_def, observed] at lookup
  by_cases fits : widen (narrow key) = key
  · have same (a : α) : (widen a == key) = (a == narrow key) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => (roundTrip a).symm.trans (congrArg narrow h),
        fun h => (congrArg widen h).trans fits⟩
    rw [ite_eq_left (beq_iff_eq.mpr fits), ← hashMap_find_value]
    simp only [same] at lookup
    exact lookup
  · have absent : value.toList.find? (fun entry => widen entry.1 == key) = none := by
      apply List.find?_eq_none.mpr
      intro entry _ h
      exact fits (by rw [← eq_of_beq h, roundTrip])
    rw [ite_eq_right (mt beq_iff_eq.mp fits)]
    rw [absent, Option.map_none] at lookup
    exact lookup

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap Int32 β) Int64 β where
  run := Cel.lookupInt32?
  correct := checked_hashMap_index_represents native Int32.toInt64 Int64.toInt32
    Int32.toInt32_toInt64 Primitives.reflect_int32_widen

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap UInt32 β) UInt64 β where
  run := Cel.lookupUInt32?
  correct := checked_hashMap_index_represents native UInt32.toUInt64 UInt64.toUInt32
    UInt32.toUInt32_toUInt64 Primitives.reflect_uint32_widen

/-- A dynamic integer key can be converted before lookup when this preserves
every key comparison. An out-of-range key matches no entry. -/
theorem converted_map_index (native : Primitives.Native)
    [Reflect α] [Reflect β] [Reflect γ] [Reflect δ]
    (entries : List (α × β)) (key : δ) (valid : Bool) (converted : γ)
    (same : ∀ candidate : α, keyEqual native (reflect key) (reflect candidate) =
      if valid then keyEqual native (reflect converted) (reflect candidate) else .ok false)
    {result : Option β} (correct : RepresentsValue result
      (mapLookup native (reflect converted) (entries.map fun (a, b) => (reflect a, reflect b)))) :
    RepresentsValue (if valid then result else none)
      (mapLookup native (reflect key) (entries.map fun (a, b) => (reflect a, reflect b))) := by
  have lookup (entries : List (α × β)) :
      mapLookup native (reflect key) (entries.map fun (a, b) => (reflect a, reflect b)) =
        if valid then mapLookup native (reflect converted) (entries.map fun (a, b) => (reflect a, reflect b))
        else .error .missingValue := by
    induction entries with
    | nil => simp [mapLookup]
    | cons entry rest ih =>
      simp only [List.map_cons, mapLookup, same, ih]
      split <;> simp [bind, Except.bind]
  rw [lookup]
  split
  · exact correct
  · exact RepresentsValue.error _

theorem signed_key_unsigned (native : Primitives.Native) (key : Int64) (candidate : UInt64) :
    keyEqual native (reflect key) (reflect candidate) =
      if Cel.toUIntOk key then keyEqual native (reflect (Cel.toUInt key)) (reflect candidate)
      else .ok false := by
  rw [membership_keyEqual_reflect, KeyEquality.correct]
  change Except.ok (Cel.Numeric.equal (Cel.Numeric.ofInt64 key) (Cel.Numeric.ofUInt64 candidate)) =
    if decide (0 ≤ key) then .ok (candidate == key.toUInt64) else .ok false
  rw [numeric_equal_signed_unsigned]
  by_cases valid : 0 ≤ key
  · have converted : key.toUInt64.toNat = key.toInt.toNat := by
      rw [Int64.toNat_toUInt64_of_le valid]
      rfl
    simp only [valid, decide_true, ite_true, Except.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq, ← UInt64.toNat_inj, converted]
    have : 0 ≤ key.toInt := by simpa using Int64.le_iff_toInt_le.mp valid
    omega
  · have neg : key.toInt < 0 := by
      simp [Int64.le_iff_toInt_le] at valid
      exact valid
    simp [valid, show key.toInt ≠ candidate.toNat by omega]

theorem unsigned_key_signed (native : Primitives.Native) (key : UInt64) (candidate : Int64) :
    keyEqual native (reflect key) (reflect candidate) =
      if Cel.toIntOk key then keyEqual native (reflect (Cel.toInt key)) (reflect candidate)
      else .ok false := by
  rw [membership_keyEqual_reflect, KeyEquality.correct]
  change Except.ok (Cel.Numeric.equal (Cel.Numeric.ofUInt64 key) (Cel.Numeric.ofInt64 candidate)) =
    if decide (key.toNat < 2 ^ 63) then .ok (candidate == key.toInt64) else .ok false
  rw [numeric_equal_unsigned_signed]
  by_cases valid : key.toNat < 2 ^ 63
  · have converted : key.toInt64.toInt = key.toNat := by
      change key.toBitVec.toInt = key.toNat
      exact BitVec.toInt_eq_toNat_of_lt (by change 2 * key.toNat < 2 ^ 64; omega)
    simp only [valid, decide_true, ite_true, Except.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq, ← Int64.toInt_inj, converted]
    exact eq_comm
  · have := candidate.toInt_lt
    simp only [valid, decide_false, Bool.false_eq_true, ite_false, Except.ok.injEq,
      decide_eq_false_iff_not]
    omega

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap UInt64 β) Int64 β where
  run value key := if Cel.toUIntOk key then value[Cel.toUInt key]? else none
  correct value key :=
    converted_map_index native value.toList key (Cel.toUIntOk key) (Cel.toUInt key)
      (signed_key_unsigned native key) (Index.correct (native := native) value (Cel.toUInt key))

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap UInt32 β) Int64 β where
  run value key := if Cel.toUIntOk key then Cel.lookupUInt32? value (Cel.toUInt key) else none
  correct value key :=
    converted_map_index native value.toList key (Cel.toUIntOk key) (Cel.toUInt key)
      (fun candidate => by rw [← Primitives.reflect_uint32_widen]; exact signed_key_unsigned native key _)
      (Index.correct (native := native) value (Cel.toUInt key))

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap Int64 β) UInt64 β where
  run value key := if Cel.toIntOk key then value[Cel.toInt key]? else none
  correct value key :=
    converted_map_index native value.toList key (Cel.toIntOk key) (Cel.toInt key)
      (unsigned_key_signed native key) (Index.correct (native := native) value (Cel.toInt key))

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap Int32 β) UInt64 β where
  run value key := if Cel.toIntOk key then Cel.lookupInt32? value (Cel.toInt key) else none
  correct value key :=
    converted_map_index native value.toList key (Cel.toIntOk key) (Cel.toInt key)
      (fun candidate => by rw [← Primitives.reflect_int32_widen]; exact unsigned_key_signed native key _)
      (Index.correct (native := native) value (Cel.toInt key))

/-- Lift the two checked integer lookups through the lossless double
conversion. This applies to direct maps and to map expressions. -/
theorem double_map_index (native : Primitives.Native) [Reflect α] [Reflect β]
    [Index native α Int64 β] [Index native α UInt64 β] (value : α)
    (entries : List (Value × Value)) (observed : reflect value = .map entries) (key : Float) :
    RepresentsValue (Cel.Numeric.lookupDouble? key
      (Index.run (native := native) value) (Index.run (native := native) value))
      (Source.index native (reflect value) (reflect key)) := by
  rw [observed]
  change RepresentsValue _ (mapIndex native (.double key.toBits) entries)
  simp only [Cel.Numeric.lookupDouble?, mapIndex]
  cases Cel.Numeric.doubleKey? key.toBits with
  | none => exact RepresentsValue.error _
  | some converted =>
    cases converted with
    | inl i =>
      have correct := Index.correct (native := native) value i
      rw [observed] at correct
      exact correct
    | inr u =>
      have correct := Index.correct (native := native) value u
      rw [observed] at correct
      exact correct

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap Int64 β) Float β where
  run := Cel.lookupDoubleInt64?
  correct value := double_map_index native value _ rfl

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap Int32 β) Float β where
  run := Cel.lookupDoubleInt32?
  correct value := double_map_index native value _ rfl

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap UInt64 β) Float β where
  run := Cel.lookupDoubleUInt64?
  correct value := double_map_index native value _ rfl

instance (native : Primitives.Native) [Reflect β] :
    Index native (Std.HashMap UInt32 β) Float β where
  run := Cel.lookupDoubleUInt32?
  correct value := double_map_index native value _ rfl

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
