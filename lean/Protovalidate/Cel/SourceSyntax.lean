module

public import Protovalidate.Cel.SourceValue

@[expose] public section

namespace Cel.Source

/-- The original CEL parse-tree literal domain, before type-directed lowering. -/
inductive Literal where
  | null
  | boolean (value : Bool)
  | signed (value : Int)
  | unsigned (value : Nat)
  | double (bits : UInt64)
  | string (value : String)
  | bytes (value : List UInt8)
  deriving Repr, DecidableEq

def Literal.value : Literal → Value
  | .null => .null
  | .boolean value => .boolean value
  | .signed value => .signed value
  | .unsigned value => .unsigned value
  | .double bits => .double (canonicalDouble bits)
  | .string value => .string value
  | .bytes value => .bytes value

/-- Original cel-go parser nodes, with no flattening, constant folding,
renaming, macro expansion, numeric widening or operator substitution. The
parser and this direct serialization are a named source-observation boundary;
the meaning of every serialized operator is defined independently in Lean. -/
inductive Expr where
  | literal (value : Literal)
  | ident (name : String)
  | select (operand : Expr) (field : String) (testOnly : Bool)
  | call (function : String) (receiver : Option Expr) (arguments : List Expr)
  | list (elements : List Expr)
  | map (entries : List (Expr × Expr))
  deriving Repr

/-- Every successful evaluation produces an empty collection. The
condition in a conditional receiver still has to be evaluated. -/
def Expr.emptyCollection : Expr → Bool
  | .map [] | .list [] => true
  | .call "dyn" none [a] => a.emptyCollection
  | .call "_?_:_" none [_,a,b] => a.emptyCollection && b.emptyCollection
  | _ => false

end Cel.Source
