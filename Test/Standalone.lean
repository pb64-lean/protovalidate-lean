import Lean
import Test.CelTypes
import Protovalidate.Cel
import Protovalidate.Codegen.Lower

/- Compare every TestTranslate proposition at its intended type. The
original Go results are kept alongside their inputs in types.jsonl.
Parentheses and other printer choices may differ. -/
open Lean Elab.Command Protovalidate.Codegen.CEL

structure Flags where
  a : Bool
  b : Bool
  c : Bool

structure Item where
  has_c : Bool
  c : Int64

structure Inner where
  has_b : Bool
  b : Option Item
  bD : Item
  tags : Array String
  items : Array Item

structure Outer where
  aD : Inner
  has_tracking_number : Bool
  price : Int64
  discount : Float
  quantity : Int64
  labels : Std.HashMap String String
  id : UInt64

run_cmd do
  let file := (← IO.getEnv "PV_TYPES").getD "Test/Parity/types.jsonl"
  let mut count := 0
  for line in ← IO.FS.lines file do
    let row ← ofExcept (Json.parse line >>= Json.getArr?)
    if row[0]? != some (.str "TestTranslate") then continue
    let input ← ofExcept (row[1]!.getStr?)
    let (ty,expected) ← ofExcept (fromJson? (α := String × String) row[5]!)
    let result ← ofExcept (compile {} input >>= (translate ·))
    let extra := if input.contains "min_len" then "(min_len : Nat)" else ""
    let cmd := s!"example {extra} (x : {ty}) : ({expected}) ↔ ({result.code.yes}) := by rfl"
    elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command cmd))
    count := count + 1
  unless count == 100 do throwError "expected all 100 standalone translations"
