module

public import Protovalidate.Cel.SourceMeaning
public import Protovalidate.Cel.BooleanLaws

@[expose] public section

namespace Cel.Source

theorem eval_has (native : Primitives.Native) (fuel : Nat) (environment : Environment)
    (receiver : Expr) (field : String) (testOnly : Bool) :
    eval native (fuel + 1) environment (.call "has" none [.select receiver field testOnly]) =
      (eval native fuel environment receiver >>= fun value => select native value field true) := rfl

theorem booleanResult_fromBoolean (value : Cel.Semantics.BooleanResult) :
    booleanResult (fromBoolean value) = value := by cases value <;> rfl

theorem accepts_iff_booleanResult (value : Result) :
    accepts value ↔ booleanResult value = .value true := by
  cases value with
  | error error => simp [accepts, booleanResult]
  | ok value =>
    cases value <;> simp [accepts, booleanResult]
    case boolean value => cases value <;> simp [accepts, booleanResult]

/-- An original-source-indexed certificate for both successful Boolean rails.
This distinguishes a false result from an error before negation, equality,
conditional evaluation or error-absorbing Boolean composition. -/
structure BooleanCertificate (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (source : Expr) where
  predicates : Cel.Semantics.BooleanPredicates
  correct : predicates.Represents (booleanResult (eval native fuel environment source))
  typed : ∀ value, eval native fuel environment source = .ok value →
    ∃ boolean, value = .boolean boolean

theorem BooleanCertificate.acceptance
    (certificate : BooleanCertificate native environment fuel source) :
    certificate.predicates.isTrue ↔ accepts (eval native fuel environment source) :=
  certificate.correct.1.trans (accepts_iff_booleanResult _).symm

def BooleanCertificate.literal (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (value : Bool) :
    BooleanCertificate native environment (fuel + 1) (.literal (.boolean value)) where
  predicates := .literal value
  correct := Cel.Semantics.BooleanPredicates.literal_represents value
  typed := by intro result success; cases success; exact ⟨value, rfl⟩

theorem fromBoolean_typed (result : Cel.Semantics.BooleanResult) :
    ∀ value, fromBoolean result = .ok value → ∃ boolean, value = .boolean boolean := by
  cases result <;> simp [fromBoolean]

def BooleanCertificate.not
    (value : BooleanCertificate native environment fuel source) :
    BooleanCertificate native environment (fuel + 1) (.call "!_" none [source]) where
  predicates := value.predicates.not
  correct := by
    simpa [eval, primitive?, booleanResult_fromBoolean] using
      Cel.Semantics.BooleanPredicates.not_represents value.correct
  typed := fromBoolean_typed _

def BooleanCertificate.and
    (left : BooleanCertificate native environment fuel leftSource)
    (right : BooleanCertificate native environment fuel rightSource) :
    BooleanCertificate native environment (fuel + 1)
      (.call "_&&_" none [leftSource, rightSource]) where
  predicates := left.predicates.and right.predicates
  correct := by
    simpa [eval, primitive?, booleanResult_fromBoolean] using
      Cel.Semantics.BooleanPredicates.and_represents left.correct right.correct
  typed := fromBoolean_typed _

def BooleanCertificate.or
    (left : BooleanCertificate native environment fuel leftSource)
    (right : BooleanCertificate native environment fuel rightSource) :
    BooleanCertificate native environment (fuel + 1)
      (.call "_||_" none [leftSource, rightSource]) where
  predicates := left.predicates.or right.predicates
  correct := by
    simpa [eval, primitive?, booleanResult_fromBoolean] using
      Cel.Semantics.BooleanPredicates.or_represents left.correct right.correct
  typed := fromBoolean_typed _

/-- Exact partial-value observation: success must carry the reflected native
value; `none` means no successful source value, not a default native value. -/
def RepresentsValue [Reflect α] (value : Option α) (source : Result) : Prop :=
  ∀ observed, source = .ok observed ↔ ∃ native, value = some native ∧ reflect native = observed

structure ValueCertificate (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (source : Expr) (α : Type) [Reflect α] where
  value : Option α
  correct : RepresentsValue value (eval native fuel environment source)

theorem RepresentsValue.some [Reflect α] (value : α) :
    RepresentsValue (some value) (.ok (reflect value)) := by
  intro observed
  simp

theorem RepresentsValue.error [Reflect α] (error : Fault) :
    RepresentsValue (none : Option α) (.error error) := by
  intro observed
  simp

def ValueCertificate.input [Reflect α] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) (name : String) (value : α)
    (observed : environment name = some (reflect value)) :
    ValueCertificate native environment (fuel + 1) (.ident name) α where
  value := some value
  correct := by
    simpa only [eval, observed, toExcept] using RepresentsValue.some value

theorem eval_primitive (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (name : String) (operation : Primitive) (arguments : List Expr)
    (recognized : primitive? name = some operation) :
    eval native (fuel + 1) environment (.call name none arguments) =
      (do
        let values ← arguments.mapM (eval native fuel environment)
        Primitives.apply native operation values) := by
  simp only [eval.eq_def, recognized]

theorem eval_primitive_unary (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (name : String) (operation : Primitive) (argument : Expr)
    (recognized : primitive? name = some operation) :
    eval native (fuel + 1) environment (.call name none [argument]) =
      (do
        let value ← eval native fuel environment argument
        Primitives.apply native operation [value]) := by
  rw [eval_primitive native environment fuel name operation _ recognized]
  simp [List.mapM_cons, List.mapM_nil, bind_assoc]

theorem eval_primitive_binary (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (name : String) (operation : Primitive) (left right : Expr)
    (recognized : primitive? name = some operation) :
    eval native (fuel + 1) environment (.call name none [left, right]) =
      (do
        let left ← eval native fuel environment left
        let right ← eval native fuel environment right
        Primitives.apply native operation [left, right]) := by
  rw [eval_primitive native environment fuel name operation _ recognized]
  simp [List.mapM_cons, List.mapM_nil, bind_assoc]

theorem RepresentsValue.bind [Reflect α] [Reflect β]
    {value : Option α} {source : Result}
    (first : RepresentsValue value source)
    (operation : α → Option β) (meaning : Value → Result)
    (step : ∀ a, RepresentsValue (operation a) (meaning (reflect a))) :
    RepresentsValue (value.bind operation) (source >>= meaning) := by
  cases source with
  | error error =>
      cases value with
      | none => exact RepresentsValue.error error
      | some value =>
          have impossible := (first (reflect value)).mpr ⟨value, rfl, rfl⟩
          cases impossible
  | ok observed =>
      obtain ⟨value, same, reflected⟩ := (first observed).mp rfl
      subst same
      subst observed
      exact step value

def ValueCertificate.literal [Reflect α] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) (literal : Literal) (value : α)
    (same : reflect value = literal.value) :
    ValueCertificate native environment (fuel + 1) (.literal literal) α where
  value := some value
  correct := by
    change RepresentsValue (some value) (.ok literal.value)
    rw [← same]
    exact RepresentsValue.some value

def ValueCertificate.unary [Reflect α] [Reflect β]
    (argument : ValueCertificate native environment fuel source α)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    (run : α → Option β)
    (law : ∀ a, RepresentsValue (run a) (Primitives.apply native operation [reflect a])) :
    ValueCertificate native environment (fuel + 1) (.call name none [source]) β where
  value := argument.value.bind run
  correct := by
    rw [eval_primitive_unary native environment fuel name operation source recognized]
    exact argument.correct.bind run (fun a => Primitives.apply native operation [a]) law

def ValueCertificate.binary [Reflect α] [Reflect β] [Reflect γ]
    (left : ValueCertificate native environment fuel leftSource α)
    (right : ValueCertificate native environment fuel rightSource β)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    (run : α → β → Option γ)
    (law : ∀ a b, RepresentsValue (run a b)
      (Primitives.apply native operation [reflect a, reflect b])) :
    ValueCertificate native environment (fuel + 1)
      (.call name none [leftSource, rightSource]) γ where
  value := left.value.bind fun a => right.value.bind (run a)
  correct := by
    rw [eval_primitive_binary native environment fuel name operation leftSource rightSource recognized]
    exact left.correct.bind _ _ fun a => right.correct.bind _ _ (law a)

theorem booleanResult_eq (source : Result) (value : Bool) :
    booleanResult source = .value value ↔ source = .ok (.boolean value) := by
  cases source with
  | error error => simp [booleanResult]
  | ok result => cases result <;> simp [booleanResult]

def ValueCertificate.boolean
    (certificate : ValueCertificate native environment fuel source Bool) :
    BooleanCertificate native environment fuel source where
  predicates := ⟨certificate.value = some true, certificate.value = some false⟩
  correct := by
    constructor <;> rw [booleanResult_eq, certificate.correct]
    all_goals simp [reflect, Reflect.reflect]
  typed := by
    intro value success
    obtain ⟨boolean, _, same⟩ := (certificate.correct value).mp success
    exact ⟨boolean, same.symm⟩

def BooleanCertificate.value
    (certificate : BooleanCertificate native environment fuel source)
    [Decidable certificate.predicates.isTrue] [Decidable certificate.predicates.isFalse] :
    ValueCertificate native environment fuel source Bool where
  value := if certificate.predicates.isTrue then some true
    else if certificate.predicates.isFalse then some false else none
  correct := by
    intro value
    constructor
    · intro success
      obtain ⟨boolean, rfl⟩ := certificate.typed value success
      cases boolean with
      | false =>
        have isFalse := certificate.correct.2.mpr (by rw [success]; rfl)
        have notTrue : ¬ certificate.predicates.isTrue := by
          intro isTrue
          exact Cel.Semantics.BooleanPredicates.represents_exclusive
            certificate.correct ⟨isTrue, isFalse⟩
        exact ⟨false, by simp [notTrue, isFalse], rfl⟩
      | true =>
        have isTrue := certificate.correct.1.mpr (by rw [success]; rfl)
        exact ⟨true, by simp [isTrue], rfl⟩
    · rintro ⟨boolean, selected, reflected⟩
      by_cases isTrue : certificate.predicates.isTrue
      · simp only [if_pos isTrue, Option.some.injEq] at selected
        subst boolean
        rw [← reflected]
        exact (booleanResult_eq _ true).mp (certificate.correct.1.mp isTrue)
      · by_cases isFalse : certificate.predicates.isFalse
        · simp only [if_neg isTrue, if_pos isFalse, Option.some.injEq] at selected
          subst boolean
          rw [← reflected]
          exact (booleanResult_eq _ false).mp (certificate.correct.2.mp isFalse)
        · simp [isTrue, isFalse] at selected

def ValueCertificate.map [Reflect α] [Reflect β]
    (certificate : ValueCertificate native environment fuel source α)
    (convert : α → β) (same : ∀ value, reflect (convert value) = reflect value) :
    ValueCertificate native environment fuel source β where
  value := certificate.value.map convert
  correct := by
    intro value
    rw [certificate.correct]
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨original, observed, reflected⟩
      exact ⟨convert original, ⟨original, observed, rfl⟩, (same original).trans reflected⟩
    · rintro ⟨converted, ⟨original, observed, rfl⟩, reflected⟩
      exact ⟨original, observed, (same original).symm.trans reflected⟩

theorem RepresentsValue.observed [Reflect α] {value : Option α} {source : Result}
    {actual : α} (law : RepresentsValue value source) (same : value = Option.some actual) :
    source = .ok (reflect actual) := (law _).mpr ⟨actual, same, rfl⟩

theorem RepresentsValue.failed [Reflect α] {source : Result}
    (law : RepresentsValue (none : Option α) source) : ∃ error, source = .error error := by
  cases source with
  | error error => exact ⟨error, rfl⟩
  | ok value => obtain ⟨_, impossible, _⟩ := (law value).mp rfl; cases impossible

def ValueCertificate.memberUnary [Reflect α] [Reflect β]
    (argument : ValueCertificate native environment fuel source α)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    (run : α → Option β)
    (law : ∀ a, RepresentsValue (run a) (Primitives.apply native operation [reflect a])) :
    ValueCertificate native environment (fuel + 1) (.call name (some source) []) β where
  value := argument.value.bind run
  correct := by
    simpa only [eval, recognized, List.mapM_nil, pure_bind, bind_pure_comp,
      bind_assoc, map_pure] using
      argument.correct.bind run (fun a => Primitives.apply native operation [a]) law

def ValueCertificate.memberBinary [Reflect α] [Reflect β] [Reflect γ]
    (left : ValueCertificate native environment fuel leftSource α)
    (right : ValueCertificate native environment fuel rightSource β)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    (run : α → β → Option γ)
    (law : ∀ a b, RepresentsValue (run a b)
      (Primitives.apply native operation [reflect a, reflect b])) :
    ValueCertificate native environment (fuel + 1)
      (.call name (some leftSource) [rightSource]) γ where
  value := left.value.bind fun a => right.value.bind (run a)
  correct := by
    simpa only [eval, recognized, List.mapM_cons, List.mapM_nil, pure_bind,
      bind_pure_comp, bind_assoc, map_pure, bind_map_left] using
      left.correct.bind _ _ fun a => right.correct.bind _ _ (law a)

def ValueCertificate.select [Reflect α] [Reflect β]
    (receiver : ValueCertificate native environment fuel source α)
    (field : String) (testOnly : Bool) (run : α → Option β)
    (law : ∀ a, RepresentsValue (run a) (Cel.Source.select native (reflect a) field testOnly)) :
    ValueCertificate native environment (fuel + 1) (.select source field testOnly) β where
  value := receiver.value.bind run
  correct := receiver.correct.bind _ _ law

def ValueCertificate.index [Reflect α] [Reflect β] [Reflect γ]
    (receiver : ValueCertificate native environment fuel receiverSource α)
    (position : ValueCertificate native environment fuel positionSource β)
    (run : α → β → Option γ)
    (law : ∀ a b, RepresentsValue (run a b) (Cel.Source.index native (reflect a) (reflect b))) :
    ValueCertificate native environment (fuel + 1)
      (.call "_[_]" none [receiverSource, positionSource]) γ where
  value := receiver.value.bind fun a => position.value.bind (run a)
  correct := receiver.correct.bind _ _ fun a => position.correct.bind _ _ (law a)

theorem eval_all_reflected [Reflect α] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) (receiver : Expr) (name : String) (body : Expr)
    (values : List α) (observed : eval native fuel environment receiver = .ok (reflect values)) :
    eval native (fuel + 1) environment (.call "all" (some receiver) [.ident name, body]) =
      fromBoolean (Cel.Semantics.BooleanResult.all (values.map fun value =>
        booleanResult (eval native fuel (environment.bind name (reflect value)) body))) := by
  simp [eval, primitive?, observed, reflect, Reflect.reflect, elements, bind, Except.bind,
    List.map_map, Function.comp_def]

theorem eval_exists_reflected [Reflect α] (native : Primitives.Native)
    (environment : Environment) (fuel : Nat) (receiver : Expr) (name : String) (body : Expr)
    (values : List α) (observed : eval native fuel environment receiver = .ok (reflect values)) :
    eval native (fuel + 1) environment (.call "exists" (some receiver) [.ident name, body]) =
      fromBoolean (Cel.Semantics.BooleanResult.any (values.map fun value =>
        booleanResult (eval native fuel (environment.bind name (reflect value)) body))) := by
  simp [eval, primitive?, observed, reflect, Reflect.reflect, elements, bind, Except.bind,
    List.map_map, Function.comp_def]

def BooleanCertificate.all [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      BooleanCertificate native (environment.bind name (reflect value)) fuel body) :
    BooleanCertificate native environment (fuel + 1)
      (.call "all" (some receiverSource) [.ident name, body]) where
  predicates := match receiver.value with
    | none => .error
    | some values => .all values fun value => (element value).predicates
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind, booleanResult,
        Cel.Semantics.BooleanPredicates.error_represents]
    | some values =>
      rw [eval_all_reflected native environment fuel receiverSource name body values
        (receiver.correct.observed observed), booleanResult_fromBoolean]
      exact Cel.Semantics.BooleanPredicates.all_represents values _ _
        (fun value _ => (element value).correct)
  typed := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind]
    | some values =>
      rw [eval_all_reflected native environment fuel receiverSource name body values
        (receiver.correct.observed observed)]
      exact fromBoolean_typed _

def BooleanCertificate.exists [Reflect α]
    (receiver : ValueCertificate native environment fuel receiverSource (List α))
    (name : String) (body : Expr)
    (element : ∀ value : α,
      BooleanCertificate native (environment.bind name (reflect value)) fuel body) :
    BooleanCertificate native environment (fuel + 1)
      (.call "exists" (some receiverSource) [.ident name, body]) where
  predicates := match receiver.value with
    | none => .error
    | some values => .any values fun value => (element value).predicates
  correct := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind, booleanResult,
        Cel.Semantics.BooleanPredicates.error_represents]
    | some values =>
      rw [eval_exists_reflected native environment fuel receiverSource name body values
        (receiver.correct.observed observed), booleanResult_fromBoolean]
      exact Cel.Semantics.BooleanPredicates.any_represents values _ _
        (fun value _ => (element value).correct)
  typed := by
    cases observed : receiver.value with
    | none =>
      obtain ⟨error, failed⟩ := RepresentsValue.failed (observed ▸ receiver.correct)
      simp [eval, primitive?, failed, bind, Except.bind]
    | some values =>
      rw [eval_exists_reflected native environment fuel receiverSource name body values
        (receiver.correct.observed observed)]
      exact fromBoolean_typed _

theorem eval_conditional (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (condition yes no : Expr) :
    eval native (fuel + 1) environment (.call "_?_:_" none [condition, yes, no]) =
      (eval native fuel environment condition >>= fun value =>
        match value with
        | .boolean true => eval native fuel environment yes
        | .boolean false => eval native fuel environment no
        | _ => .error .typeMismatch) := by
  simp only [eval, primitive?]
  cases eval native fuel environment condition with
  | error error => rfl
  | ok value => cases value <;> try rfl
                case boolean value => cases value <;> rfl

def ValueCertificate.conditional [Reflect α]
    (condition : ValueCertificate native environment fuel conditionSource Bool)
    (yes : ValueCertificate native environment fuel yesSource α)
    (no : ValueCertificate native environment fuel noSource α) :
    ValueCertificate native environment (fuel + 1)
      (.call "_?_:_" none [conditionSource, yesSource, noSource]) α where
  value := condition.value.bind fun value => if value then yes.value else no.value
  correct := by
    rw [eval_conditional]
    exact condition.correct.bind _ _ (fun value => by
      cases value
      · exact no.correct
      · exact yes.correct)

def BooleanCertificate.conditional
    (condition : BooleanCertificate native environment fuel conditionSource)
    (yes : BooleanCertificate native environment fuel yesSource)
    (no : BooleanCertificate native environment fuel noSource)
    [Decidable condition.predicates.isTrue] [Decidable condition.predicates.isFalse]
    [Decidable yes.predicates.isTrue] [Decidable yes.predicates.isFalse]
    [Decidable no.predicates.isTrue] [Decidable no.predicates.isFalse] :
    BooleanCertificate native environment (fuel + 1)
      (.call "_?_:_" none [conditionSource, yesSource, noSource]) :=
  (condition.value.conditional yes.value no.value).boolean

def negateBoolean : Value → Result
  | .boolean value => .ok (.boolean (!value))
  | _ => .error .typeMismatch

theorem negate_boolean_result (value : Result) :
    (do pure (.boolean (!(← booleanValue value)))) = value >>= negateBoolean := by
  cases value with
  | error error => rfl
  | ok value => cases value <;> rfl

theorem eval_notEqual (native : Primitives.Native) (environment : Environment)
    (fuel : Nat) (left right : Expr) :
    eval native (fuel + 1) environment (.call "_!=_" none [left, right]) =
      eval native (fuel + 1) environment (.call "_==_" none [left, right]) >>= negateBoolean := by
  have notEqualPrimitive : primitive? "_!=_" = none := by decide
  have equalPrimitive : primitive? "_==_" = some .equal := rfl
  simp only [eval, notEqualPrimitive, equalPrimitive, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, bind_pure_comp, bind_map_left, keyEqual]
  congr 1
  funext a
  congr 1
  funext b
  simpa only [bind_pure_comp] using
    negate_boolean_result (Primitives.apply native .equal [a, b])

def ValueCertificate.notEqual
    (equal : ValueCertificate native environment (fuel + 1)
      (.call "_==_" none [left, right]) Bool) :
    ValueCertificate native environment (fuel + 1)
      (.call "_!=_" none [left, right]) Bool where
  value := equal.value.map (!·)
  correct := by
    rw [eval_notEqual]
    rw [Option.map_eq_bind]
    exact equal.correct.bind (fun value => some (!value)) negateBoolean
      (fun value => RepresentsValue.some (!value))

end Cel.Source
