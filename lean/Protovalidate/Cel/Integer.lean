module

@[expose] public section

namespace Cel.Semantics.Signed64

def inRange (value : Int) : Bool :=
  -9223372036854775808 ≤ value && value ≤ 9223372036854775807

def checked (value : Int) : Option Int := if inRange value then some value else none

def add (a b : Int) : Option Int := checked (a + b)
def sub (a b : Int) : Option Int := checked (a - b)
def mul (a b : Int) : Option Int := checked (a * b)
def neg (a : Int) : Option Int := checked (-a)

def divisionDefined (a b : Int) : Bool :=
  b != 0 && !(a == -9223372036854775808 && b == -1)

def div (a b : Int) : Option Int :=
  if divisionDefined a b then some (a.tdiv b) else none

def mod (a b : Int) : Option Int :=
  if divisionDefined a b then some (a.tmod b) else none

end Cel.Semantics.Signed64

namespace Cel.Semantics.Unsigned64

def checked (value : Nat) : Option Nat :=
  if value < 18446744073709551616 then some value else none

def add (a b : Nat) : Option Nat := checked (a + b)
def mul (a b : Nat) : Option Nat := checked (a * b)
def sub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def div (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
def mod (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)

end Cel.Semantics.Unsigned64

namespace Cel.Semantics

def index (values : List α) (position : Int) : Option α :=
  if position < 0 then none else values[position.toNat]?

end Cel.Semantics
