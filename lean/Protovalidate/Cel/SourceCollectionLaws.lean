module

public import Protovalidate.Cel.SourceCompilerNumeric
public import Protovalidate.Cel.SourceUniqueLaws
import all Init.Data.List.Control

@[expose] public section

namespace Cel.Source

def prependResult (head tail : Value) : Result :=
  match tail with
  | .list values => .ok (.list (head :: values))
  | _ => .error .typeMismatch

theorem RepresentsValue.prepend [Reflect α] {head : Option α} {tail : Option (List α)}
    {headSource tailSource : Result} (first : RepresentsValue head headSource)
    (rest : RepresentsValue tail tailSource) :
    RepresentsValue (do pure ((← head) :: (← tail)))
      (do prependResult (← headSource) (← tailSource)) :=
  first.bind (fun first => tail.bind (fun rest => Option.some (first :: rest)))
    (fun first => tailSource >>= prependResult first) fun first =>
      rest.bind (fun rest => Option.some (first :: rest)) (prependResult (reflect first))
        (fun rest => RepresentsValue.some (first :: rest))

theorem list_result_cons (head : Result) (tail : Except Fault (List Value)) :
    (.list <$> (do pure ((← head) :: (← tail)))) =
      (do prependResult (← head) (← (.list <$> tail))) := by
  cases head <;> cases tail <;> rfl

structure SequenceCertificate (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (sources : List Expr) (α : Type) [Reflect α] where
  value : Option (List α)
  correct : RepresentsValue value (.list <$> sources.mapM (eval native fuel environment))

def SequenceCertificate.nil [Reflect α] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) : SequenceCertificate native environment fuel [] α where
  value := some []
  correct := RepresentsValue.some []

def SequenceCertificate.cons [Reflect α]
    (head : ValueCertificate native environment fuel source α)
    (tail : SequenceCertificate native environment fuel sources α) :
    SequenceCertificate native environment fuel (source :: sources) α where
  value := do pure ((← head.value) :: (← tail.value))
  correct := by
    simp only [List.mapM_cons]
    rw [list_result_cons]
    exact head.correct.prepend tail.correct

def SequenceCertificate.finish [Reflect α]
    (items : SequenceCertificate native environment fuel sources α) :
    ValueCertificate native environment (fuel + 1) (.list sources) (List α) where
  value := items.value
  correct := by simpa only [eval, bind_pure_comp] using items.correct

theorem RepresentsValue.traverse [Reflect α] (values : List ι)
    (compiled : ι → Option α) (meaning : ι → Result)
    (preserves : ∀ value, RepresentsValue (compiled value) (meaning value)) :
    RepresentsValue (values.mapM compiled) (.list <$> values.mapM meaning) := by
  induction values with
  | nil => exact RepresentsValue.some []
  | cons value values ih =>
    cases head : compiled value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (head ▸ preserves value)
      simp only [List.mapM_cons, head, failed, Option.bind_none, bind, Except.bind,
        Functor.map, Except.map]
      exact RepresentsValue.error _
    | some first =>
      have firstObserved := (preserves value).observed head
      cases tail : values.mapM compiled with
      | none =>
        obtain ⟨error, failed⟩ := RepresentsValue.failed (tail ▸ ih)
        cases sourceTail : values.mapM meaning with
        | error error =>
          simp only [List.mapM_cons, head, firstObserved, sourceTail,
            Option.bind_some, tail, Option.bind_none, bind, Except.bind,
            Functor.map, Except.map]
          exact RepresentsValue.error _
        | ok rest => simp [sourceTail, Functor.map, Except.map] at failed
      | some rest =>
        have restObserved := ih.observed tail
        cases sourceTail : values.mapM meaning with
        | error error => simp [sourceTail, Functor.map, Except.map] at restObserved
        | ok sourceRest =>
          have same : sourceRest = rest.map reflect := by
            simpa [sourceTail, reflect, Reflect.reflect, Functor.map, Except.map] using restObserved
          subst sourceRest
          simp only [List.mapM_cons, head, tail, firstObserved, sourceTail,
            bind, Except.bind, Functor.map, Except.map, Option.bind_some,
            pure, Except.pure, Option.bind, Option.map]
          exact RepresentsValue.some (first :: rest)

theorem elements_empty {source : Expr} {value : Value} {native : Primitives.Native}
    {fuel : Nat} {environment : Environment} (empty : source.emptyCollection)
    (success : eval native fuel environment source = .ok value) : elements value = .ok [] := by
  induction fuel generalizing source with
  | zero => cases success
  | succ n ih =>
    unfold Expr.emptyCollection at empty
    split at empty
    · have : value = .map [] := (Except.ok.inj success).symm
      rw [this]; rfl
    · have : value = .list [] := (Except.ok.inj success).symm
      rw [this]; rfl
    · exact ih empty success
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp empty
      rw [eval_conditional] at success
      cases called : eval native n environment _ <;> rw [called] at success
      · cases success
      rename_i v
      cases v <;> try cases success
      case boolean b =>
        cases b
        · exact ih right success
        · exact ih left success
    · contradiction

/-- Generated modules cannot unfold `List.filterM`. Both `filter` and the
three-argument form of `map` use this empty case. -/
theorem filterM_empty (p : Value → Except Fault Bool) :
    List.filterM p [] = pure [] := by
  simp [List.filterM, List.filterAuxM]

/-- Evaluate the receiver even if its body is unreachable. At the call
site, definitional equality identifies the traversal in the original
source and checks what that exact operation returns on no elements. -/
def ValueCertificate.emptyTraversal [Reflect ρ] [Reflect α]
    (collection : ValueCertificate native environment fuel source ρ)
    (original : Expr) (answer : α)
    (empty : source.emptyCollection) {visit : List Value → Result}
    (shape : eval native (fuel+1) environment original =
      (do let xs ← elements (← eval native fuel environment source); visit xs))
    (base : visit [] = .ok (reflect answer)) :
    ValueCertificate native environment (fuel + 1) original α where
  value := collection.value.map (fun _ => answer)
  correct := by
    rw [shape]
    cases h : collection.value with
    | none =>
      obtain ⟨e,err⟩ := RepresentsValue.failed (h ▸ collection.correct)
      rw [err]
      exact RepresentsValue.error _
    | some v =>
      have ok := collection.correct.observed h
      rw [ok]
      simp only [bind, Except.bind, elements_empty empty ok, base]
      exact RepresentsValue.some answer

def ValueCertificate.listMap [Reflect α] [Reflect β]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body β) :
    ValueCertificate native environment (fuel + 1)
      (.call "map" (some receiverSource) [.ident name, body]) (List β) where
  value := receiver.value >>= fun values => values.mapM fun value => (element value).value
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp only [eval, primitive?, failed, bind, Except.bind, Option.bind_none]
      exact RepresentsValue.error _
    | some values =>
      have successful := receiver.correct.observed observed
      simpa [eval, primitive?, successful, reflect, Reflect.reflect, elements,
        bind, Except.bind, List.mapM_map, Function.comp_def,
        Functor.map, Except.map, pure, Except.pure] using
        RepresentsValue.traverse values (fun value => (element value).value)
          (fun value => eval native fuel (environment.bind name (reflect value)) body)
          (fun value => (element value).correct)

def ValueCertificate.dyn [Reflect α]
    (value : ValueCertificate native environment fuel source α) :
    ValueCertificate native environment (fuel + 1) (.call "dyn" none [source]) α where
  value := value.value
  correct := by simpa [eval, primitive?] using value.correct

/-- Restore the original tree and fuel after certifying a selection path
across transparent `dyn` calls. The two evaluations must agree exactly. -/
def ValueCertificate.atSource [Reflect α]
    (certificate : ValueCertificate native environment fuel source α)
    (depth : Nat) (original : Expr)
    (same : eval native depth environment original = eval native fuel environment source) :
    ValueCertificate native environment depth original α where
  value := certificate.value
  correct := same.symm ▸ certificate.correct

def selectExpr (source : Expr) : List String → Expr
  | [] => source
  | field :: rest => selectExpr (.select source field false) rest

def selectFields (native : Primitives.Native) (receiver : Value) : List String → Result
  | [] => .ok receiver
  | field :: rest => select native receiver field false >>= fun value => selectFields native value rest

theorem eval_selectExpr (native : Primitives.Native) (environment : Environment) (fuel : Nat)
    (source : Expr) (fields : List String) :
    eval native (fuel + fields.length) environment (selectExpr source fields) =
      (eval native fuel environment source >>= fun receiver => selectFields native receiver fields) := by
  induction fields generalizing source fuel with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, selectExpr, selectFields]
    cases eval native fuel environment source <;> rfl
  | cons field rest ih =>
    rw [List.length_cons, selectExpr, Nat.add_comm rest.length, ← Nat.add_assoc, ih]
    simp only [eval, bind_assoc, selectFields]

/-- Certify a path at its final value. The source may use a default-object
sentinel at any intermediate selection, while each Lean getter follows the
corresponding default message. -/
def ValueCertificate.selectPath [Reflect α] [Reflect β]
    (receiver : ValueCertificate native environment fuel source α) (fields : List String)
    (run : α → Option β)
    (law : ∀ a, RepresentsValue (run a) (selectFields native (reflect a) fields)) :
    ValueCertificate native environment (fuel + fields.length) (selectExpr source fields) β where
  value := receiver.value.bind run
  correct := by
    rw [eval_selectExpr]
    exact receiver.correct.bind _ _ law

/-- As for value selection, presence must traverse the source path before
comparing the final observation. A missing ancestor is a default object. -/
def ValueCertificate.hasPath [Reflect α]
    (receiver : ValueCertificate native environment fuel source α)
    (fields : List String) (name : String) (present : α → Bool)
    (law : ∀ a, RepresentsValue (some (present a))
      (selectFields native (reflect a) fields >>= fun v => Cel.Source.select native v name true)) :
    ValueCertificate native environment (fuel + fields.length + 1)
      (.call "has" none [.select (selectExpr source fields) name false]) Bool where
  value := receiver.value.bind fun a => some (present a)
  correct := by
    rw [eval_has, eval_selectExpr, bind_assoc]
    exact receiver.correct.bind _ _ law

theorem RepresentsValue.filterAux [Reflect α] (values acc : List α)
    (compiled : α → Option Bool) (meaning : Value → Result)
    (preserves : ∀ value, RepresentsValue (compiled value) (meaning (reflect value))) :
    RepresentsValue (List.filterAuxM compiled values acc)
      (.list <$> List.filterAuxM (fun value => booleanValue (meaning value))
        (values.map reflect) (acc.map reflect)) := by
  induction values generalizing acc with
  | nil => exact RepresentsValue.some acc
  | cons value values ih =>
    cases observed : compiled value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ preserves value)
      simp only [List.map_cons, List.filterAuxM, observed, failed,
        booleanValue, Option.bind_none, bind, Except.bind, Functor.map, Except.map]
      exact RepresentsValue.error _
    | some selected =>
      have successful : meaning (reflect value) = .ok (.boolean selected) :=
        (preserves value).observed observed
      simp only [List.map_cons, List.filterAuxM, observed, successful, booleanValue]
      cases selected with
      | false => exact ih acc
      | true => exact ih (value :: acc)

theorem RepresentsValue.filter [Reflect α] (values : List α)
    (compiled : α → Option Bool) (meaning : Value → Result)
    (preserves : ∀ value, RepresentsValue (compiled value) (meaning (reflect value))) :
    RepresentsValue (values.filterM compiled)
      (.list <$> (values.map reflect).filterM (fun value => booleanValue (meaning value))) := by
  have aux := RepresentsValue.filterAux values [] compiled meaning preserves
  cases observed : List.filterAuxM compiled values [] with
  | none =>
    obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ aux)
    cases source : List.filterAuxM (fun value => booleanValue (meaning value))
        (values.map reflect) [] with
    | error error =>
      simp only [List.filterM, observed, source, bind, Except.bind, Functor.map,
        Except.map, Option.bind_none]
      exact RepresentsValue.error _
    | ok rest => simp [source, Functor.map, Except.map] at failed
  | some rest =>
    have successful := aux.observed observed
    cases source : List.filterAuxM (fun value => booleanValue (meaning value))
        (values.map reflect) [] with
    | error error => simp [source, Functor.map, Except.map] at successful
    | ok sourceRest =>
      have same : sourceRest = rest.map reflect := by
        simpa [source, reflect, Reflect.reflect, Functor.map, Except.map] using successful
      subst sourceRest
      simp only [List.filterM, observed, source, bind, Except.bind, Functor.map,
        Except.map, Option.bind_some, pure, Except.pure, ← List.map_reverse]
      change RepresentsValue (Option.some rest.reverse) (.ok (.list ((rest.map reflect).reverse)))
      rw [← List.map_reverse]
      exact RepresentsValue.some rest.reverse

def ValueCertificate.listFilter [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body Bool) :
    ValueCertificate native environment (fuel + 1)
      (.call "filter" (some receiverSource) [.ident name, body]) (List α) where
  value := receiver.value >>= fun values => values.filterM fun value => (element value).value
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp only [eval, primitive?, failed, bind, Except.bind, Option.bind_none]
      exact RepresentsValue.error _
    | some values =>
      have successful := receiver.correct.observed observed
      simpa [eval, primitive?, successful, reflect, Reflect.reflect, elements,
        bind, Except.bind, Functor.map, Except.map, pure, Except.pure] using
        RepresentsValue.filter values (fun value => (element value).value)
          (fun value => eval native fuel (environment.bind name value) body)
          (fun value => (element value).correct)

theorem RepresentsValue.boolean_option {value : Option Bool} {source : Result}
    (preserves : RepresentsValue value source) :
    (booleanValue source).toOption = value := by
  cases observed : value with
  | none =>
    obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ preserves)
    simp [failed, booleanValue, Except.toOption]
  | some value =>
    rw [preserves.observed observed]
    rfl

theorem represents_boolean_option (value : Except Fault Bool) :
    RepresentsValue value.toOption (.boolean <$> value) := by
  cases value with
  | error error => exact RepresentsValue.error error
  | ok value => exact RepresentsValue.some value

@[simp] theorem except_toOption_map (value : Except ε α) (function : α → β) :
    (function <$> value).toOption = value.toOption.map function := by
  cases value <;> rfl

theorem except_toOption_mapM (values : List α) (function : α → Except ε β) :
    (values.mapM function).toOption = values.mapM (fun value => (function value).toOption) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mapM_cons]
    cases first : function head with
    | error error => rfl
    | ok value =>
      cases rest : tail.mapM function <;>
        simp only [rest, Except.toOption] at ih <;>
        simp [rest, ← ih, bind, Except.bind, pure, Except.pure, Except.toOption]

def ValueCertificate.existsOne [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body Bool) :
    ValueCertificate native environment (fuel + 1)
      (.call "exists_one" (some receiverSource) [.ident name, body]) Bool where
  value := receiver.value >>= fun values =>
    (values.mapM fun value => (element value).value).map fun results => results.count true == 1
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp only [eval, primitive?, failed, bind, Except.bind, Option.bind_none]
      exact RepresentsValue.error _
    | some values =>
      have successful := receiver.correct.observed observed
      have observations :
          (values.mapM fun value => booleanValue
            (eval native fuel (environment.bind name (reflect value)) body)).toOption =
          values.mapM (fun value => (element value).value) := by
        rw [except_toOption_mapM]
        congr 1
        funext value
        exact (element value).correct.boolean_option
      have preserved :=
        represents_boolean_option ((fun results : List Bool => results.count true == 1) <$>
          values.mapM (fun value => booleanValue
            (eval native fuel (environment.bind name (reflect value)) body)))
      rw [except_toOption_map, observations] at preserved
      simp only [Functor.map_map] at preserved
      simpa [eval, primitive?, successful, reflect, Reflect.reflect, elements,
        bind, Except.bind, Functor.map, Except.map, pure, Except.pure,
        List.mapM_map, Function.comp_def] using preserved

def ValueCertificate.existsOneAlias [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body Bool) :
    ValueCertificate native environment (fuel + 1)
      (.call "existsOne" (some receiverSource) [.ident name, body]) Bool where
  value := (receiver.existsOne name body element).value
  correct := by
    have same : eval native (fuel + 1) environment
        (.call "existsOne" (some receiverSource) [.ident name, body]) =
        eval native (fuel + 1) environment
          (.call "exists_one" (some receiverSource) [.ident name, body]) := rfl
    rw [same]
    exact (receiver.existsOne name body element).correct

def mapValues (meaning : Value → Result) : Value → Result
  | .list values => .list <$> values.mapM meaning
  | _ => .error .typeMismatch

theorem RepresentsValue.mapValues [Reflect α] [Reflect β]
    {values : Option (List α)} {source : Result} (first : RepresentsValue values source)
    (compiled : α → Option β) (meaning : Value → Result)
    (preserves : ∀ value, RepresentsValue (compiled value) (meaning (reflect value))) :
    RepresentsValue (values >>= fun values => values.mapM compiled)
      (source >>= mapValues meaning) :=
  first.bind _ _ fun values => by
    change RepresentsValue _ (.list <$> (values.map reflect).mapM meaning)
    simpa only [List.mapM_map, Function.comp_def] using
      RepresentsValue.traverse values compiled (fun value => meaning (reflect value)) preserves

def ValueCertificate.filteredMap [Reflect α] [Reflect β]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (predicate body : Expr)
    (selected : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel predicate Bool)
    (element : ∀ value : α,
      ValueCertificate native (environment.bind name (reflect value)) fuel body β) :
    ValueCertificate native environment (fuel + 1)
      (.call "map" (some receiverSource) [.ident name, predicate, body]) (List β) where
  value := receiver.value >>= fun values =>
    (values.filterM fun value => (selected value).value) >>= fun values =>
      values.mapM fun value => (element value).value
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp only [eval, primitive?, failed, bind, Except.bind, Option.bind_none]
      exact RepresentsValue.error _
    | some values =>
      have successful := receiver.correct.observed observed
      have filtered := RepresentsValue.filter values (fun value => (selected value).value)
        (fun value => eval native fuel (environment.bind name value) predicate)
        (fun value => (selected value).correct)
      have mapped := filtered.mapValues (fun value => (element value).value)
        (fun value => eval native fuel (environment.bind name value) body)
        (fun value => (element value).correct)
      simp only [bind_map_left, mapValues] at mapped
      simpa [eval, primitive?, successful, reflect, Reflect.reflect, elements,
        bind, Except.bind, Functor.map, Except.map, pure, Except.pure] using mapped

namespace Compiler

@[simp] theorem count_true_map (values : List α) (predicate : α → Bool) :
    (values.map predicate).count true = values.countP predicate := by
  simp [List.count, List.countP_map, Function.comp_def]

class ElementEquality (native : Primitives.Native) (α : Type) [Reflect α] where
  compare : α → α → Bool
  correct : ∀ a b, Primitives.equal native (reflect a) (reflect b) = .ok (compare a b)

theorem equal_from_apply (native : Primitives.Native) (a b : Value) (result : Bool)
    (preserves : Primitives.apply native .equal [a, b] = .ok (.boolean result)) :
    Primitives.equal native a b = .ok result := by
  change ((do pure (.boolean (← Primitives.equal native a b))) : Result) =
    .ok (.boolean result) at preserves
  cases observed : Primitives.equal native a b with
  | error error => simp [observed, bind, Except.bind] at preserves
  | ok value =>
    have same : value = result := by
      simpa [observed, bind, Except.bind, pure, Except.pure] using preserves
    exact congrArg Except.ok same

section
open Primitives

/-- CEL compares list lengths first, then compares corresponding elements at
the remaining recursion depth. Scalar equality works at any positive depth. -/
theorem list_isEqv (native : Native) [Reflect α] (compare : α → α → Bool)
    (scalar : ∀ n (a b : α), equalAt native (n + 1) (reflect a) (reflect b) = .ok (compare a b))
    (xs ys : List α) :
    RepresentsValue (some (xs.isEqv ys compare)) (Primitives.apply native .equal [reflect xs, reflect ys]) := by
  have pairs (n : Nat) (as bs : List α) (same : as.length = bs.length) :
      ((as.map reflect).zip (bs.map reflect)).allM (fun (x, y) => equalAt native (n + 1) x y) =
        .ok (as.isEqv bs compare) := by
    induction as generalizing bs with
    | nil => cases bs <;> simp_all [pure, Except.pure]
    | cons a as ih =>
      cases bs with
      | nil => simp at same
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at same
        cases h : compare a b <;>
          simp [List.isEqv, h, scalar, ih bs same, bind, Except.bind, pure, Except.pure]
  change RepresentsValue _ (do pure (.boolean (← equal native (reflect xs) (reflect ys))))
  suffices h : equal native (reflect xs) (reflect ys) = .ok (xs.isEqv ys compare) from by
    rw [h]
    exact RepresentsValue.some _
  change equal native (.list (xs.map reflect)) (.list (ys.map reflect)) = _
  unfold equal
  rw [depth, depth, Nat.add_comm 1, Nat.add_comm 1, Nat.add_succ, Nat.succ_add, equalAt]
  by_cases same : xs.length = ys.length
  · simp only [comparisonNumbers?, numericValue?, List.length_map, same,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact pairs _ _ _ same
  · simp [comparisonNumbers?, numericValue?, List.isEqv_eq_decide, same, pure, Except.pure]

theorem list_equal (native : Native) [Reflect α] [DecidableEq α]
    (scalar : ∀ n (a b : α), equalAt native (n + 1) (reflect a) (reflect b) = .ok (decide (a = b)))
    (xs ys : List α) :
    RepresentsValue (some (decide (xs = ys))) (Primitives.apply native .equal [reflect xs, reflect ys]) := by
  have same : xs.isEqv ys (· == ·) = decide (xs = ys) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [← same]
  exact list_isEqv native _ scalar xs ys

instance (native : Native) : Binary native .equal (List Int64) (List Int64) Bool where
  run a b := some (decide (a = b))
  correct := list_equal native (by
    intro n a b
    simpa only [equalAt, equal, depth, reflect, Reflect.reflect] using
      equal_from_apply native _ _ _ (signed_equal native a b))

instance (native : Native) : Binary native .equal (List UInt64) (List UInt64) Bool where
  run a b := some (decide (a = b))
  correct := list_equal native (by
    intro n a b
    simpa only [equalAt, equal, depth, reflect, Reflect.reflect] using
      equal_from_apply native _ _ _ (unsigned_equal native a b))

theorem reflect_numeric_list [Reflect α] [NumericView α] (xs : List α) :
    reflect (xs.map NumericView.value) = reflect xs := by
  change Value.list ((xs.map NumericView.value).map reflect) = .list (xs.map reflect)
  simp only [List.map_map, Function.comp_def, NumericView.preserves]

instance (native : Native) [Reflect α] [Reflect β] [NumericView α] [NumericView β]
    [MixedNumeric α β] : Binary native .equal (List α) (List β) Bool where
  run xs ys := some ((xs.map NumericView.value).isEqv (ys.map NumericView.value) Cel.Numeric.equal)
  correct xs ys := by
    have scalar (n : Nat) (a b : Cel.Numeric.Value) :
        equalAt native (n + 1) (reflect a) (reflect b) = .ok (Cel.Numeric.equal a b) := by
      simp only [equalAt, comparisonNumbers_reflect, equal_ofNumeric, Cel.Numeric.equal, Cel.Numeric.compare]
    simpa only [reflect_numeric_list] using list_isEqv native Cel.Numeric.equal scalar
      (xs.map NumericView.value) (ys.map NumericView.value)

instance (native : Native) [Floating native] : Binary native .equal (List Float) (List Float) Bool where
  run xs ys := some (xs.isEqv ys Cel.floatEq)
  correct := list_isEqv native Cel.floatEq (by
    intro n a b
    simpa only [equalAt, equal, depth, reflect, Reflect.reflect] using
      equal_from_apply native _ _ _ (double_equal native (Floating.ieee (native := native)) a b))

end

instance (native : Primitives.Native) : ElementEquality native Int64 where
  compare a b := decide (a = b)
  correct a b := equal_from_apply native _ _ _ (Primitives.signed_equal native a b)

instance (native : Primitives.Native) : ElementEquality native UInt64 where
  compare a b := decide (a = b)
  correct a b := equal_from_apply native _ _ _ (unsigned_equal native a b)

instance (native : Primitives.Native) : ElementEquality native NullValue where
  compare := (· == ·)
  correct a b := by
    cases a; cases b
    simp only [Primitives.equal, Primitives.depth, reflect, Reflect.reflect]
    rfl

instance (native : Primitives.Native) : ElementEquality native Bool where
  compare a b := a == b
  correct a b := equal_from_apply native _ _ _ (Primitives.boolean_equal native a b)

instance (native : Primitives.Native) : ElementEquality native String where
  compare a b := a == b
  correct a b := equal_from_apply native _ _ _ (Primitives.string_equal native a b)

instance (native : Primitives.Native) : ElementEquality native ByteArray where
  compare a b := decide (a = b)
  correct a b := equal_from_apply native _ _ _ (Primitives.bytes_equal native a b)

instance (native : Primitives.Native) [Floating native] : ElementEquality native Float where
  compare := Cel.floatEq
  correct a b := equal_from_apply native _ _ _
    (Primitives.double_equal native (Floating.ieee (native := native)) a b)

instance [Reflect α] [Reflect β] [AsList α β] (native : Primitives.Native)
    [ElementEquality native β] : Unary native .unique α Bool where
  run values := some (decide (Cel.uniqueBy (ElementEquality.compare (native := native)) (AsList.toList values)))
  correct values := by
    rw [← AsList.correct values]
    exact Primitives.unique_represents native (ElementEquality.compare (native := native))
      (ElementEquality.correct (native := native)) (AsList.toList values)

@[simp] theorem array_filter_length (values : Array α) (predicate : α → Bool) :
    (values.filter predicate).size = (values.toList.filter predicate).length := by
  rw [← Array.length_toList, Array.toList_filter]

instance [Reflect α] (native : Primitives.Native) : Unary native .size (List α) Int64 where
  run values := if values.length < 9223372036854775808 then
    some (Int64.ofNat values.length) else none
  correct values := by
    simpa [reflect, Reflect.reflect] using Primitives.array_size_represents native values.toArray

/-- A Boolean collection element has a value exactly when it evaluates to
true or to false. Express that test as a single guard for option_mapM_guard. -/
theorem option_bool_guard (yes no : Prop) [Decidable yes] [Decidable no] :
    (if yes then some true else if no then some false else none) =
      if yes ∨ no then some (decide yes) else none := by
  by_cases h : yes <;> by_cases n : no <;> simp [h, n]

@[simp] theorem option_mapM_guard (values : List α) (condition : α → Prop)
    [DecidablePred condition] (value : α → β) :
    values.mapM (fun item => if condition item then some (value item) else none) =
      if ∀ item ∈ values, condition item then some (values.map value) else none := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    simp only [List.mapM_cons, ih, List.forall_mem_cons, List.map_cons]
    by_cases first : condition head
    · by_cases rest : ∀ item ∈ tail, condition item <;> simp [first, rest]
    · simp [first]

@[simp] theorem option_mapM_some (values : List α) (value : α → β) :
    values.mapM (fun item => some (value item)) = some (values.map value) := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp [List.mapM_cons, ih]

-- The higher-order pattern above cannot infer a function from a bare binder.
theorem option_mapM_id (values : List α) : values.mapM some = some values := by
  simpa only [List.map_id, id_eq] using option_mapM_some values id

theorem option_filterAuxM_guard (values acc : List α) (condition : α → Prop)
    [DecidablePred condition] (predicate : α → Bool) :
    List.filterAuxM (fun item => if condition item then some (predicate item) else none) values acc =
      if ∀ item ∈ values, condition item then some ((values.filter predicate).reverse ++ acc) else none := by
  induction values generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons head tail ih =>
    simp only [List.filterAuxM, List.forall_mem_cons]
    by_cases first : condition head
    · by_cases rest : ∀ item ∈ tail, condition item
      · cases selected : predicate head <;>
          simp [first, rest, selected, ih, List.filter_cons, List.reverse_cons, List.append_assoc]
      · simp [first, rest, ih]
    · simp [first]

@[simp] theorem option_filterM_guard (values : List α) (condition : α → Prop)
    [DecidablePred condition] (predicate : α → Bool) :
    values.filterM (fun item => if condition item then some (predicate item) else none) =
      if ∀ item ∈ values, condition item then some (values.filter predicate) else none := by
  simp only [List.filterM, option_filterAuxM_guard]
  split <;> simp_all

@[simp] theorem option_filterM_some (values : List α) (predicate : α → Bool) :
    values.filterM (fun item => some (predicate item)) = some (values.filter predicate) := by
  simpa using option_filterM_guard values (fun _ => True) predicate

end Compiler

end Cel.Source
