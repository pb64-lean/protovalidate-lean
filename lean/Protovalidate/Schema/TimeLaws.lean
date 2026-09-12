module

public import Protovalidate.Cel.Time

@[expose] public section

namespace Protovalidate.Schema

@[simp] theorem timestamp_equal (a b : Cel.Timestamp) :
    (a == b) = (a.toTotalNanos == b.toTotalNanos) := rfl

@[simp] theorem timestamp_less (a b : Cel.Timestamp) :
    (a < b) ↔ a.toTotalNanos < b.toTotalNanos := Iff.rfl

@[simp] theorem timestamp_lessEqual (a b : Cel.Timestamp) :
    (a ≤ b) ↔ a.toTotalNanos ≤ b.toTotalNanos := Iff.rfl

@[simp] theorem duration_equal (a b : Cel.Duration) :
    (a == b) = (a.toTotalNanos == b.toTotalNanos) := rfl

@[simp] theorem duration_less (a b : Cel.Duration) :
    (a < b) ↔ a.toTotalNanos < b.toTotalNanos := Iff.rfl

@[simp] theorem duration_lessEqual (a b : Cel.Duration) :
    (a ≤ b) ↔ a.toTotalNanos ≤ b.toTotalNanos := Iff.rfl

@[simp] theorem timestamp_constant (seconds : Int64) (nanos : Int32) :
    (Cel.Timestamp.mk seconds nanos).toTotalNanos = seconds.toInt * 1000000000 + nanos.toInt := rfl

@[simp] theorem duration_constant (seconds : Int64) (nanos : Int32) :
    (Cel.Duration.mk seconds nanos).toTotalNanos = seconds.toInt * 1000000000 + nanos.toInt := rfl

end Protovalidate.Schema
