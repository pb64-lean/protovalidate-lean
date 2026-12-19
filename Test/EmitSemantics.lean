import Lean.Parser
import Protovalidate.Codegen.Lower

open Protovalidate.Codegen.CEL

private def context (env : Lean.Environment) (name : String) : Except String Context := do
  let root ← match name with
    | "Array EnumValue" => pure (.seq (.enum "EnumValue"))
    | _ => do Ty.ofLean (← Lean.Parser.runParserCategory env `term name)
  let width := if name == "Batch Int32" then Ty.i32 else .u32
  return {root, closed := true
          field := fun owner key => do
            let ty ← match owner,key with
              | "Batch Int32","rows" | "Batch UInt32","rows" => pure (Ty.seq (.msg s!"Row {width}"))
              | "Batch Int32","tag" | "Batch UInt32","tag" => pure .string
              | "Row Int32","count" | "Row UInt32","count" => pure width
              | "Row Int32","inner" | "Row UInt32","inner" => pure (.msg "Inner")
              | "Inner","qty" => pure .u32
              | "SparseLabels","labels" => pure (.map .u64 .string)
              | "ChildRequest","user_id" => pure .u64
              | "ChildRequest","child" => pure (.msg "Inner")
              | "Implicit","f" => pure .f32
              | "Implicit","d" => pure .f64
              | "Implicit","raw" => pure .bytes
              | "Variants","a" => pure .string
              | "Variants","b" | "Variants","qty" => pure .i32
              | _,_ => throw s!"unknown field {owner}.{key}"
            let group := if owner == "Variants" && key != "qty" then some "choice" else none
            return {name := key, ty, oneof := group,
                    optional := key == "inner" || key == "child" || (owner == "Variants" && key == "qty")
                    implicitPresence := owner == "Implicit" || owner == "Inner"}}

private def emit (env : Lean.Environment) (row : String) : Except String (String × String) := do
  let [name,ty,input,status,expr] := row.splitOn "\t" | throw "malformed semantic fixture"
  let x ← translate (← compile (← context env ty) expr)
  unless x.code.ty == .bool do throw "non-boolean expression"
  let d := s!"def {name} ({x.binder} : {ty}) : Bool × Bool :=\n  (decide ({x.code.yes}), decide ({x.code.no}))\n"
  let want ← match status with
    | "true" => pure "(true, false)"
    | "false" => pure "(false, true)"
    | "error" => pure "(false, false)"
    | _ => throw "invalid outcome"
  let test := s!"  check {quote name} ({name} ({input})) {want}\n"
  return (d,test)

def main (args : List String) : IO Unit := do
  let rows ← IO.FS.lines (args.headD "Test/Parity/semantic.tsv")
  unless rows.size == 313 do throw (IO.userError "semantic corpus size changed")
  let extra ← IO.FS.lines (args.tail.headD "Test/cel_regressions.tsv")
  unless extra.size == 388 do throw (IO.userError "regression corpus size changed")
  IO.println "
import Protovalidate.Cel
set_option linter.unusedVariables false
namespace Oracle
inductive EnumValue where
  | known
  | unknown (value : Int32)
  deriving BEq
def EnumValue.toInt32 : EnumValue → Int32
  | .known => 1
  | .unknown value => value
structure Inner where
  qty : UInt32
  deriving Inhabited
structure ChildRequest where
  user_id : UInt64
  child : Option Inner
structure Row (α : Type) where
  count : α
  inner : Option Inner
structure Batch (α : Type) where
  tag : String
  rows : Array (Row α)
structure SparseLabels where
  labels : Std.HashMap UInt64 String
structure Implicit where
  f : Float32
  d : Float
  raw : ByteArray
inductive Choice where
  | a (s : String)
  | b (x : Int32)
structure Variants where
  choice : Option Choice
  qty : Option Int32
"
  let env ← Lean.mkEmptyEnvironment
  let mut tests := #[]
  for row in rows ++ extra do
    match emit env row with
    | .ok (decl,test) => IO.println decl; tests := tests.push test
    | .error e => throw (IO.userError s!"{row}: {e}")
  IO.println "
end Oracle
open Oracle
private def check (name : String) (got expected : Bool × Bool) : IO Unit := do
  unless got == expected do
    throw (IO.userError s!\"{name}: got {got}, expected {expected}\")
private def reference : IO Unit := do"
  IO.print (String.join tests[:rows.size].toList)
  IO.println "def main : IO Unit := do\n  reference"
  IO.print (String.join tests[rows.size:].toList)
  IO.println s!"  IO.println \"All 313 CEL-Go outcomes and {extra.size} regression cases matched\""
