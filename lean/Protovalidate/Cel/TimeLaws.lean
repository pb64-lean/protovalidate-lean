module

public import Protovalidate.Cel
public import Protovalidate.Cel.TimeMeaning

public section

namespace Cel.Semantics.Time

theorem duration_int_preserves (d : Cel.Duration) :
    (Cel.Conversion.convert? (β := Int64) d).map Int64.toInt = some (durationInt d.toTotalNanos) := by
  change some (Int64.ofIntClamp d.toTotalNanos).toInt = _
  generalize d.toTotalNanos = n
  unfold durationInt durationChecked Int64.ofIntClamp
  simp only [Int64.toInt_minValue, Int64.toInt_maxValue]
  repeat' split
  all_goals simp [Int64.toInt_maxValue] <;> omega

theorem timestamp_normalization (n : Int)
    (h : google.protobuf.Timestamp.inRange n = true) :
    (google.protobuf.Timestamp.ofTotalNanos n).toTotalNanos = n := by
  simp only [google.protobuf.Timestamp.inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : (Int64.ofInt (n / 1000000000)).toInt = n / 1000000000 := by
    apply Int64.toInt_ofInt_of_le <;> omega
  have hn : (Int32.ofInt (n % 1000000000)).toInt = n % 1000000000 := by
    apply Int32.toInt_ofInt_of_le <;> omega
  simp only [google.protobuf.Timestamp.ofTotalNanos, google.protobuf.Timestamp.toTotalNanos,
    hs, hn]
  omega

theorem duration_normalization (n : Int)
    (h : google.protobuf.Duration.inRange n = true) :
    (google.protobuf.Duration.ofTotalNanos n).toTotalNanos = n := by
  simp only [google.protobuf.Duration.inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : (Int64.ofInt (n.tdiv 1000000000)).toInt = n.tdiv 1000000000 := by
    apply Int64.toInt_ofInt_of_le <;>
      simp only [Int.tdiv_eq_ediv, show Int.sign 1000000000 = 1 from rfl] <;>
        split <;> omega
  have hn : (Int32.ofInt (n.tmod 1000000000)).toInt = n.tmod 1000000000 := by
    apply Int32.toInt_ofInt_of_le <;>
      simp only [Int.tmod_eq_emod] <;> split <;> omega
  simp only [google.protobuf.Duration.ofTotalNanos, google.protobuf.Duration.toTotalNanos,
    hs, hn]
  have := Int.tmod_add_mul_tdiv n 1000000000
  omega

theorem duration_adapt_preserves (d : Cel.Duration) :
    d.asCEL.toTotalNanos = durationInt d.toTotalNanos := by
  unfold google.protobuf.Duration.asCEL
  rw [duration_normalization]
  · exact Option.some.inj (duration_int_preserves d)
  · simp only [google.protobuf.Duration.inRange, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨d.celNanos.le_toInt, d.celNanos.toInt_lt⟩

private theorem timestamp_checked (n : Int) :
    (if google.protobuf.Timestamp.inRange n then
      some (google.protobuf.Timestamp.ofTotalNanos n).toTotalNanos else none) =
      timestampChecked n := by
  by_cases h : google.protobuf.Timestamp.inRange n = true
  · have bounds := h
    simp only [google.protobuf.Timestamp.inRange, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp [timestampChecked, h, bounds, timestamp_normalization n h]
  · have bounds : ¬ (-62135596800000000000 ≤ n ∧ n < 253402300800000000000) := by
      simpa only [google.protobuf.Timestamp.inRange, Bool.and_eq_true, decide_eq_true_eq] using h
    simp [timestampChecked, h, bounds]

private theorem duration_checked (n : Int) :
    (if google.protobuf.Duration.inRange n then
      some (google.protobuf.Duration.ofTotalNanos n).toTotalNanos else none) =
      durationChecked n := by
  by_cases h : google.protobuf.Duration.inRange n = true
  · have bounds := h
    simp only [google.protobuf.Duration.inRange, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp [durationChecked, h, bounds, duration_normalization n h]
  · have bounds : ¬ (-9223372036854775808 ≤ n ∧ n < 9223372036854775808) := by
      simpa only [google.protobuf.Duration.inRange, Bool.and_eq_true, decide_eq_true_eq] using h
    simp [durationChecked, h, bounds]

private theorem duration_bind (n : Int) (k : Int → Option Int) :
    (durationChecked n).bind k = if google.protobuf.Duration.inRange n then k n else none := by
  simp [durationChecked, google.protobuf.Duration.inRange, apply_ite (Option.bind · k)]

private theorem checked_and (p q : Bool) (value : Option Int) :
    (if p && q then value else none) = (if p then if q then value else none else none) := by
  cases p <;> simp

theorem timestamp_add_preserves (a : Cel.Timestamp) (b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.addOk a b then some (a + b).toTotalNanos else none) =
      timestampAddDuration a.toTotalNanos b.toTotalNanos := by
  change (if a.valid && b.valid && google.protobuf.Timestamp.inRange _ then _ else _) = _
  simp only [ha, hb, Bool.true_and]
  exact timestamp_checked _

theorem timestamp_sub_preserves (a : Cel.Timestamp) (b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.subOk a b then some (a - b).toTotalNanos else none) =
      timestampSubDuration a.toTotalNanos b.toTotalNanos := by
  change (if a.valid && b.valid && google.protobuf.Duration.inRange _ &&
    google.protobuf.Timestamp.inRange _ then _ else _) = _
  simp only [timestampSubDuration, Option.bind_eq_bind, duration_bind, timestampAddDuration,
    ← Int.sub_eq_add_neg, ha, hb, Bool.true_and, checked_and]
  rw [← timestamp_checked]
  rfl

theorem duration_add_timestamp_preserves (a : Cel.Duration) (b : Cel.Timestamp)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.addOk a b then some (a + b).toTotalNanos else none) =
      timestampAddDuration b.toTotalNanos a.toTotalNanos := by
  change (if a.valid && b.valid && google.protobuf.Timestamp.inRange _ then _ else _) = _
  simp only [ha, hb, Bool.true_and, Int.add_comm a.toTotalNanos b.toTotalNanos]
  exact timestamp_checked _

theorem timestamp_difference_preserves (a b : Cel.Timestamp)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.subOk a b then some (a - b).toTotalNanos else none) =
      timestampDifference a.toTotalNanos b.toTotalNanos := by
  have seconds (t : Cel.Timestamp) (ht : t.valid = true) :
      t.toTotalNanos / 1000000000 = t.seconds.toInt := by
    simp only [google.protobuf.Timestamp.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    unfold google.protobuf.Timestamp.toTotalNanos
    omega
  have total : (a.seconds.toInt - b.seconds.toInt) * 1000000000 +
      (a.toTotalNanos % 1000000000 - b.toTotalNanos % 1000000000) =
      a.toTotalNanos - b.toTotalNanos := by
    have := seconds a ha
    have := seconds b hb
    omega
  change (if a.valid && b.valid && google.protobuf.Duration.inRange _ &&
    google.protobuf.Duration.inRange _ then _ else _) = _
  simp only [timestampDifference, seconds a ha, seconds b hb, Option.bind_eq_bind, duration_bind,
    total, ha, hb, Bool.true_and, checked_and]
  rw [← duration_checked]
  rfl

theorem duration_add_preserves (a b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.addOk a b then some (a + b).toTotalNanos else none) =
      durationAdd a.toTotalNanos b.toTotalNanos := by
  change (if a.valid && b.valid && google.protobuf.Duration.inRange _ then _ else _) = _
  simp only [ha, hb, Bool.true_and]
  exact duration_checked _

theorem duration_sub_preserves (a b : Cel.Duration)
    (ha : a.valid = true) (hb : b.valid = true) :
    (if Cel.subOk a b then some (a - b).toTotalNanos else none) =
      durationSub a.toTotalNanos b.toTotalNanos := by
  change (if a.valid && b.valid && google.protobuf.Duration.inRange _ then _ else _) = _
  simp only [ha, hb, Bool.true_and]
  exact duration_checked _

theorem duration_neg_preserves (a : Cel.Duration) (ha : a.valid = true) :
    (if Cel.negOk a then some (-a).toTotalNanos else none) = durationNeg a.toTotalNanos := by
  change (if a.valid && google.protobuf.Duration.inRange _ then _ else _) = _
  simp only [ha, Bool.true_and]
  exact duration_checked _

end Cel.Semantics.Time
