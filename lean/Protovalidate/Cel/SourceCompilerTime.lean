module

public import Protovalidate.Cel.SourceCompilerLaws

@[expose] public section

namespace Cel.Source.Compiler

class Clock (native : Primitives.Native) (evaluationTime : Cel.Timestamp) : Prop where
  observed : native.now = evaluationTime.toTotalNanos

def now (native : Primitives.Native) (evaluationTime : Cel.Timestamp) [Clock native evaluationTime]
    (environment : Environment) (fuel : Nat)
    (observed : environment "now" = some (.timestamp native.now)) :
    ValueCertificate native environment (fuel + 1) (.ident "now") Cel.Timestamp :=
  ValueCertificate.input native environment fuel "now" evaluationTime (by
    simpa only [Clock.observed (native := native) (evaluationTime := evaluationTime), reflect, Reflect.reflect] using observed)

class TimeParsing (native : Primitives.Native) : Prop where
  timestamp : ∀ value, native.timestampParse value =
    (Cel.Timestamp.parse? value).map (·.toTotalNanos)
  duration : ∀ value, native.durationParse value =
    (Cel.Duration.parse? value).map (·.toTotalNanos)

def timestampLiteral (native : Primitives.Native) [TimeParsing native]
    (environment : Environment) (fuel : Nat) (text : String) (value : Cel.Timestamp)
    (parsed : (Cel.Timestamp.parse? text).map (·.toTotalNanos) = some value.toTotalNanos) :
    ValueCertificate native environment (fuel + 2)
      (.call "timestamp" none [.literal (.string text)]) Cel.Timestamp where
  value := some value
  correct := by
    simp only [eval, primitive?, Literal.value, List.mapM_cons, List.mapM_nil,
      bind, Except.bind, pure, Except.pure, Primitives.apply,
      TimeParsing.timestamp (native := native), parsed, Option.map_some, toExcept]
    exact RepresentsValue.some value

def durationLiteral (native : Primitives.Native) [TimeParsing native]
    (environment : Environment) (fuel : Nat) (text : String) (value : Cel.Duration)
    (parsed : (Cel.Duration.parse? text).map (·.toTotalNanos) = some value.toTotalNanos) :
    ValueCertificate native environment (fuel + 2)
      (.call "duration" none [.literal (.string text)]) Cel.Duration where
  value := some value
  correct := by
    simp only [eval, primitive?, Literal.value, List.mapM_cons, List.mapM_nil,
      bind, Except.bind, pure, Except.pure, Primitives.apply,
      TimeParsing.duration (native := native), parsed, Option.map_some, toExcept]
    exact RepresentsValue.some value

theorem timestamp_represents (native : Primitives.Native) [TimeParsing native] (value : String) :
    RepresentsValue (if Cel.timestampOk value then some (Cel.timestamp value) else none)
      (Primitives.apply native .timestamp [reflect value]) := by
  change RepresentsValue (if Cel.timestampOk value then some (Cel.timestamp value) else none)
    (toExcept ((native.timestampParse value).map Value.timestamp) .invalidFormat)
  rw [TimeParsing.timestamp (native := native)]
  cases observed : Cel.Timestamp.parse? value with
  | none =>
    simp only [Cel.timestampOk, Cel.timestamp, observed, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.map_none, toExcept]
    exact RepresentsValue.error _
  | some parsed =>
    simp only [Cel.timestampOk, Cel.timestamp, observed, Option.isSome_some,
      ↓reduceIte, Option.getD_some, Option.map_some, toExcept]
    exact RepresentsValue.some parsed

theorem duration_represents (native : Primitives.Native) [TimeParsing native] (value : String) :
    RepresentsValue (if Cel.durationOk value then some (Cel.duration value) else none)
      (Primitives.apply native .duration [reflect value]) := by
  change RepresentsValue (if Cel.durationOk value then some (Cel.duration value) else none)
    (toExcept ((native.durationParse value).map Value.duration) .invalidFormat)
  rw [TimeParsing.duration (native := native)]
  cases observed : Cel.Duration.parse? value with
  | none =>
    simp only [Cel.durationOk, Cel.duration, observed, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.map_none, toExcept]
    exact RepresentsValue.error _
  | some parsed =>
    simp only [Cel.durationOk, Cel.duration, observed, Option.isSome_some,
      ↓reduceIte, Option.getD_some, Option.map_some, toExcept]
    exact RepresentsValue.some parsed

instance (native : Primitives.Native) [TimeParsing native] : Unary native .timestamp String Cel.Timestamp where
  run value := if Cel.timestampOk value then some (Cel.timestamp value) else none
  correct := timestamp_represents native

instance (native : Primitives.Native) [TimeParsing native] : Unary native .duration String Cel.Duration where
  run value := if Cel.durationOk value then some (Cel.duration value) else none
  correct := duration_represents native

instance (native : Primitives.Native) : Unary native .timestamp Cel.Timestamp Cel.Timestamp where
  run := some
  correct value := RepresentsValue.some value

instance (native : Primitives.Native) : Unary native .duration Cel.Duration Cel.Duration where
  run := some
  correct value := RepresentsValue.some value

instance (native : Primitives.Native) : Binary native .equal Cel.Timestamp Cel.Timestamp Bool where
  run a b := some (a == b)
  correct a b := by
    simp only [Primitives.apply, Primitives.equal, Primitives.depth, reflect, Reflect.reflect]
    exact RepresentsValue.some (a == b)

instance (native : Primitives.Native) : Binary native .equal Cel.Duration Cel.Duration Bool where
  run a b := some (a == b)
  correct a b := by
    simp only [Primitives.apply, Primitives.equal, Primitives.depth, reflect, Reflect.reflect]
    exact RepresentsValue.some (a == b)

instance (native : Primitives.Native) : Binary native .less Cel.Timestamp Cel.Timestamp Bool where
  run a b := some (decide (a < b))
  correct a b := by
    have observed : Primitives.apply native .less [reflect a, reflect b] =
        .ok (reflect (decide (a < b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_eq_lt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .lessEqual Cel.Timestamp Cel.Timestamp Bool where
  run a b := some (decide (a ≤ b))
  correct a b := by
    have observed : Primitives.apply native .lessEqual [reflect a, reflect b] =
        .ok (reflect (decide (a ≤ b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_ne_gt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greater Cel.Timestamp Cel.Timestamp Bool where
  run a b := some (decide (a > b))
  correct a b := by
    have observed : Primitives.apply native .greater [reflect a, reflect b] =
        .ok (reflect (decide (a > b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_eq_gt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greaterEqual Cel.Timestamp Cel.Timestamp Bool where
  run a b := some (decide (a ≥ b))
  correct a b := by
    have observed : Primitives.apply native .greaterEqual [reflect a, reflect b] =
        .ok (reflect (decide (a ≥ b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_ne_lt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .less Cel.Duration Cel.Duration Bool where
  run a b := some (decide (a < b))
  correct a b := by
    have observed : Primitives.apply native .less [reflect a, reflect b] =
        .ok (reflect (decide (a < b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_eq_lt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .lessEqual Cel.Duration Cel.Duration Bool where
  run a b := some (decide (a ≤ b))
  correct a b := by
    have observed : Primitives.apply native .lessEqual [reflect a, reflect b] =
        .ok (reflect (decide (a ≤ b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_ne_gt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greater Cel.Duration Cel.Duration Bool where
  run a b := some (decide (a > b))
  correct a b := by
    have observed : Primitives.apply native .greater [reflect a, reflect b] =
        .ok (reflect (decide (a > b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_eq_gt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

instance (native : Primitives.Native) : Binary native .greaterEqual Cel.Duration Cel.Duration Bool where
  run a b := some (decide (a ≥ b))
  correct a b := by
    have observed : Primitives.apply native .greaterEqual [reflect a, reflect b] =
        .ok (reflect (decide (a ≥ b))) := by
      simp [Primitives.apply, reflect, Reflect.reflect, Primitives.ordered,
        Primitives.comparisonNumbers?, Primitives.numericValue?,
        bind, Except.bind, pure, Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp [Int.compare_ne_lt]
      rfl
    rw [observed]
    exact RepresentsValue.some _

end Cel.Source.Compiler
