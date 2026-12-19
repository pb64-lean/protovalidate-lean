module

@[expose] public section

namespace Cel.Semantics.Time

def timestampChecked (nanoseconds : Int) : Option Int :=
  if -62135596800000000000 ≤ nanoseconds ∧ nanoseconds < 253402300800000000000 then
    some nanoseconds
  else none

def durationChecked (nanoseconds : Int) : Option Int :=
  if -9223372036854775808 ≤ nanoseconds ∧ nanoseconds < 9223372036854775808 then
    some nanoseconds
  else none

/-- Integer conversion of an input protobuf duration follows AsDuration.
Parsing and time arithmetic use the checked range above. -/
def durationInt (nanoseconds : Int) : Int :=
  (durationChecked nanoseconds).getD
    (if nanoseconds < 0 then -9223372036854775808 else 9223372036854775807)

def timestampAddDuration (timestamp duration : Int) : Option Int :=
  timestampChecked (timestamp + duration)

def timestampSubDuration (timestamp duration : Int) : Option Int := do
  let negated ← durationChecked (-duration)
  timestampAddDuration timestamp negated

def timestampDifference (left right : Int) : Option Int := do
  let seconds := left / 1000000000 - right / 1000000000
  let whole ← durationChecked (seconds * 1000000000)
  durationChecked (whole + (left % 1000000000 - right % 1000000000))

def durationAdd (left right : Int) : Option Int := durationChecked (left + right)
def durationSub (left right : Int) : Option Int := durationChecked (left - right)
def durationNeg (value : Int) : Option Int := durationChecked (-value)

end Cel.Semantics.Time
