module

public import Protovalidate.Cel.SourceSyntax

namespace Protovalidate.Codegen.CEL

open Cel.Source

/-- Fold the *original* syntax, including receiver and key expressions. -/
public def fold (f : Expr → List α → α) (e : Expr) : α :=
  f e (match e with
    | .select x .. => [fold f x]
    | .call _ (some x) args => fold f x :: args.map (fun a => fold f a)
    | .call _ none args | .list args => args.map (fun a => fold f a)
    | .map pairs => pairs.flatMap fun p => [fold f p.1, fold f p.2]
    | _ => [])
termination_by sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | (rename_i h; have := List.sizeOf_lt_of_mem h; cases p; simp at *; omega)

public def depth := fold fun _ ds => ds.foldl max 0 + 1

public def hex (n digits : Nat) : String := Id.run do
  let mut s := ""
  for j in [:digits] do
    let d := n / 16 ^ (digits - j - 1) % 16
    s := s.push (Char.ofNat (if d < 10 then d + 48 else d + 87))
  return s

private def quoted (cel : Bool) (s : String) : String := Id.run do
  let mut text := "\""
  for c in s.toList do
    text := match c with
      | '\n' => text ++ "\\n"
      | '\r' => text ++ "\\r"
      | '\t' => text ++ "\\t"
      | '"' => text ++ "\\\""
      | '\\' => text ++ "\\\\"
      | _ =>
        if cel && c.toNat < 32 then text ++ "\\x" ++ hex c.toNat 2
        else if !cel && (c.toNat < 32 || c.toNat == 127) then text ++ "\\u" ++ hex c.toNat 4
        else text.push c
  return text.push '"'

/-- Strings embedded in generated Lean source. -/
public def quote := quoted false

/-- CEL literals displayed in violation messages use two-digit hex for
control characters and leave U+007F intact. -/
public def quoteCEL := quoted true

private def literal : Literal → String
  | .null => ".null"
  | .boolean b => s!".boolean {b}"
  | .signed i => s!".signed ({i})"
  | .unsigned n => s!".unsigned {n}"
  | .double bits => ".double 0x" ++ hex bits.toNat 16
  | .bytes bytes => s!".bytes {bytes}"
  | .string s => ".string " ++ quote s

private def paired : List String → List String
  | k::v::xs => s!"({k}, {v})" :: paired xs
  | _ => []

/-- Stable `cel2lean -json` display only. No lowering or proof consumes this text. -/
public def renderSource : Expr → String := fold fun e xs =>
  let list (ys : List String) := "[" ++ String.intercalate ", " ys ++ "]"
  match e with
  | .literal v => s!"(.literal ({literal v}))"
  | .ident name => s!"(.ident {quote name})"
  | .select _ field test => s!"(.select {xs.headD ""} {quote field} {test})"
  | .call name none _ => s!"(.call {quote name} none {list xs})"
  | .call name (some _) _ => s!"(.call {quote name} (some {xs.headD ""}) {list xs.tail})"
  | .list _ => s!"(.list {list xs})"
  | .map _ => s!"(.map {list (paired xs)})"

end Protovalidate.Codegen.CEL
