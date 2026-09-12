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

def timestampAddDuration (timestamp duration : Int) : Option Int :=
  timestampChecked (timestamp + duration)

def timestampSubDuration (timestamp duration : Int) : Option Int :=
  timestampChecked (timestamp - duration)

def timestampDifference (left right : Int) : Option Int :=
  durationChecked (left - right)

def durationAdd (left right : Int) : Option Int := durationChecked (left + right)
def durationSub (left right : Int) : Option Int := durationChecked (left - right)
def durationNeg (value : Int) : Option Int := durationChecked (-value)

end Cel.Semantics.Time
