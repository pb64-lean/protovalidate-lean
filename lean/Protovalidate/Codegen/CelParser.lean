module

public import Protovalidate.Cel.SourceSyntax
import CommonUtils.Codecs.Hex
import Protovalidate.Cel.ParseDouble
import Protovalidate.Codegen.Source

/-!
Macro-free CEL. Parsing deliberately precedes name resolution, projection
selection, type checking and any simplification. Offsets count code points.
-/

namespace Protovalidate.Codegen.CEL

open Cel.Source
open CommonUtils.Codecs.Hex (nibbleVal?)

private inductive Token where
  | id (name : String) | field (name : String) | sym (op : String)
  | number (text : String) (real unsigned : Bool)
  | constant (value : Literal)
  | eof
  deriving Inhabited

private abbrev Input := Array Char
private def ch (s : Input) (i : Nat) := s.getD i '\x00'

private def scan (s : Input) (start : Nat) (p : Char → Bool) : Nat := Id.run do
  for i in [start:s.size] do
    if !p (ch s i) then return i
  return s.size

private def slice (s : Input) (i j : Nat) := String.ofList (s.extract i j).toList

private def escape (s : Input) (i : Nat) (bytes : Bool) : Except String (Char × Nat × Bool) := do
  let c := ch s i
  let oct := c ≥ '0' && c ≤ '3'
  let unicode := c == 'u' || c == 'U'
  let count := if oct then 3 else if c == 'x' || c == 'X' then 2
    else if c == 'u' then 4 else if c == 'U' then 8 else 0
  if count > 0 then
    if bytes && unicode then throw "Unicode escape in byte literal"
    let start := if oct then i else i + 1
    let mut value := 0
    for j in [start:start + count] do
      let some d := nibbleVal? (ch s j) | throw "invalid escape digits"
      if oct && d ≥ 8 then throw "invalid escape digits"
      value := value * (if oct then 8 else 16) + d
    unless value.isValidChar do throw "invalid Unicode scalar"
    return (Char.ofNat value, start + count, bytes)
  let c ← match c with
    | 'a' => pure '\x07' | 'b' => pure '\x08' | 'f' => pure '\x0c' | 'n' => pure '\n'
    | 'r' => pure '\r' | 't' => pure '\t' | 'v' => pure '\x0b'
    | '\\' | '"' | '\'' | '?' | '`' => pure c
    | _ => throw "invalid escape"
  return (c, i+1, false)

private def quoted (s : Input) (start : Nat) (raw bytes : Bool) :
    Except String (Token × Nat) := do
  let q := ch s start
  let triple := ch s (start+1) == q && ch s (start+2) == q
  let width := if triple then 3 else 1
  let mut i := start + width
  let mut out := ByteArray.empty
  for _ in [i:s.size] do
    if i ≥ s.size then break
    let c := ch s i
    if c == q && (!triple || (ch s (i+1) == q && ch s (i+2) == q)) then
      if bytes then return (.constant (.bytes out.data.toList), i + width)
      let some text := String.fromUTF8? out | throw "invalid UTF-8"
      return (.constant (.string text), i + width)
    if c == '\r' || c == '\n' then
      unless triple do throw "newline in quoted string"
      out := out.push 10
      i := i + if c == '\r' && ch s (i+1) == '\n' then 2 else 1
    else if c == '\\' && !raw then
      let (d, j, single) ← escape s (i+1) bytes
      out := if single then out.push d.toUInt8 else out ++ (String.singleton d).toUTF8
      i := j
    else
      out := out ++ (String.singleton c).toUTF8
      i := i + 1
  throw "unterminated literal"

private def numeral (s : Input) (i : Nat) : Except String (Token × Nat) := do
  let hex := ch s i == '0' && ch s (i+1) == 'x'
  let mut j := if hex then scan s (i+2) Char.isHexDigit else scan s i Char.isDigit
  if hex && j == i+2 then throw "missing hexadecimal digits"
  let mut real := false
  if !hex && ch s j == '.' && (ch s (j+1)).isDigit then
    real := true
    j := scan s (j+1) Char.isDigit
  if !hex && (ch s j).toLower == 'e' then
    real := true
    j := j + 1
    if ch s j == '-' || ch s j == '+' then j := j + 1
    unless (ch s j).isDigit do throw "missing exponent digits"
    j := scan s j Char.isDigit
  let unsigned := !real && (ch s j).toLower == 'u'
  return (.number (slice s i j) real unsigned, if unsigned then j+1 else j)

private def nextToken (s : Input) (i : Nat) : Except String (Token × Nat) := do
  let c := ch s i
  let bytes := c.toLower == 'b'
  let k := if bytes then i+1 else i
  let raw := (ch s k).toLower == 'r'
  let q := if raw then k+1 else k
  if ch s q == '"' || ch s q == '\'' then return ← quoted s q raw bytes
  if c.isDigit || (c == '.' && (ch s (i+1)).isDigit) then return ← numeral s i
  if c == '`' then
    let j := scan s (i+1) fun x => x.isAlphanum || "_./- ".contains x
    unless j > i+1 && ch s j == '`' do throw "invalid escaped field"
    return (.field (slice s (i+1) j), j+1)
  if c.isAlpha || c == '_' then
    let j := scan s (i+1) fun x => x.isAlphanum || x == '_'
    let tok := match slice s i j with
      | "true" => Token.constant (.boolean true)
      | "false" => .constant (.boolean false)
      | "null" => .constant .null
      | "in" => .sym "in"
      | name => .id name
    return (tok,j)
  let op := slice s i (i+2)
  if ["==","!=",">=","<=","&&","||"].contains op then return (.sym op, i+2)
  if ".,(){}[]?:+-*/%<>!".contains c then return (.sym (String.singleton c),i+1)
  throw s!"unexpected character {c}"

private abbrev Stream := Array (Nat × Token)
private def tokenize (text : String) : Except String Stream := do
  if text.length > 100000 then throw "CEL expression exceeds 100000 code points"
  let s := text.toList.toArray
  let mut i := 0
  let mut ts := #[]
  for _ in [:s.size] do
    if i == s.size then break
    if " \t\r\n\x0c".contains (ch s i) then i := i+1
    else if ch s i == '/' && ch s (i+1) == '/' then i := scan s (i+2) (· != '\n')
    else
      let (tok,j) ← (nextToken s i).mapError (s!"at {i}: " ++ ·)
      ts := ts.push (i, tok)
      i := j
  return ts.push (s.size,.eof)

private abbrev Parser := ReaderT Stream (StateT Nat (Except String))

private def peek : Parser Token := do return ((← read).getD (← get) (0,.eof)).2
private def take : Parser Token := do
  let t ← peek
  modify (· + 1)
  return t

private def failAt (msg : String) : Parser α := do
  let (pos,_) := (← read).getD (← get) (0,.eof)
  throw s!"at {pos}: {msg}"

private def eat (op : String) : Parser Bool := do
  if let .sym other ← peek then
    if op == other then discard take; return true
  return false

private def need (op : String) : Parser Unit := do
  unless ← eat op do failAt s!"expected '{op}'"

private def number (text : String) (real unsigned negative : Bool) : Parser Expr := do
  if real then
    let some bits := Cel.Decimal.parseBits? ((if negative then "-" else "") ++ text)
      | failAt "invalid double literal"
    return .literal (.double bits)
  let hex := text.startsWith "0x"
  let mut n := 0
  for c in (if hex then text.toList.drop 2 else text.toList) do
    let some d := nibbleVal? c | failAt "invalid integer literal"
    n := n * (if hex then 16 else 10) + d
    if n ≥ 2^64 then failAt "integer literal overflow"
  if unsigned then return .literal (.unsigned n)
  if n > 2^63 || (!negative && n == 2^63) then failAt "signed literal overflow"
  return .literal (.signed (if negative then -(n : Int) else n))

private def precedence : String → Nat
  | "?" => 1 | "||" => 2 | "&&" => 3
  | "==" | "!=" | "<" | ">" | "<=" | ">=" | "in" => 4
  | "+" | "-" => 5 | "*" | "/" | "%" => 6
  | _ => 0

private def infixName (op : String) := if op == "in" then "@in" else "_" ++ op ++ "_"

/-- Match the balanced binary tree in the default CEL-Go parser. -/
private def balance (op : String) (terms : Array Expr) : Expr :=
  if terms.size ≤ 1 then terms[0]?.getD (.literal .null) else
    let mid := (terms.size+1) / 2
    .call op none [balance op (terms.extract 0 mid), balance op (terms.extract mid terms.size)]
termination_by terms.size
decreasing_by all_goals simp; omega

private def separated (close : String) (trailing : Bool) (item : Parser α) : Parser (List α) := do
  let mut items := #[]
  for _ in [:(← read).size] do
    if ← eat close then return items.toList
    if trailing && items.isEmpty then
      if ← eat "," then need close; return []
    items := items.push (← item)
    if !(← eat ",") then need close; return items.toList
    if !trailing then
      if ← eat close then failAt "trailing comma in arguments"
  failAt "unterminated list"

private def reserved (name : String) : Bool :=
  ["as","break","const","continue","else","for","function","if","import","let","loop",
   "package","namespace","return","var","void","while"].contains name

private def primary (sub : Parser Expr) (negative : Bool) : Parser Expr := do
  let leading ← eat "."
  if leading && !((← peek) matches .id _) then failAt "expected identifier"
  match ← take with
  | .id id =>
    if reserved id then failAt s!"reserved identifier '{id}'"
    let name := if leading then "." ++ id else id
    if ← eat "(" then return .call name none (← separated ")" false sub)
    return .ident name
  | .constant lit => return .literal lit
  | .number text real unsigned => number text real unsigned negative
  | .sym "(" => let e ← sub; need ")"; return e
  | .sym "[" => return .list (← separated "]" true sub)
  | .sym "{" =>
    let pair := do let k ← sub; need ":"; pure (k, ← sub)
    return .map (← separated "}" true pair)
  | _ => failAt "expected expression"

private def operand (sub : Parser Expr) : Parser Expr := do
  let mut op := ""
  let mut count := 0
  if let .sym s ← peek then
    if s == "-" || s == "!" then
      op := s
      for _ in [:(← read).size] do
        if !(← eat s) then break
        count := count+1
  let signed := op == "-" && count == 1 && ((← peek) matches .number _ _ false)
  -- A signed literal is also a primary inside the logical-not production.
  let innerSign ← if op == "!" then eat "-" else pure false
  if innerSign && !((← peek) matches .number _ _ false) then failAt "expected signed literal"
  let mut e ← primary sub (signed || innerSign)
  for step in [:(← read).size] do
    if step > 250 then failAt "CEL recursion limit exceeded"
    if ← eat "[" then
      e := .call "_[_]" none [e, ← sub]
      need "]"
    else if ← eat "." then
      match ← take with
      | .id name =>
        if ← eat "(" then e := .call name (some e) (← separated ")" false sub)
        else e := .select e name false
      | .field name => e := .select e name false
      | _ => failAt "expected field or method"
    else break
  if !signed && count % 2 == 1 then return .call (op ++ "_") none [e]
  return e

private def expression : Nat → Nat → Nat → Parser Expr
  | 0, _, _ => failAt "CEL recursion limit exceeded"
  | fuel+1, nesting, minPrec => do
    if nesting > 250 then failAt "CEL recursion limit exceeded"
    let mut e ← operand (expression fuel (nesting+1) 1)
    for step in [:(← read).size] do
      if step > 252 then failAt "CEL recursion limit exceeded"
      let .sym op ← peek | break
      let prec := precedence op
      if prec < minPrec then break
      discard take
      if op == "?" then
        let yes ← expression fuel nesting 2
        need ":"
        return .call "_?_:_" none [e, yes, ← expression fuel (nesting+1) 1]
      let right ← expression fuel nesting (prec+1)
      if op == "&&" || op == "||" then
        let mut terms := #[e,right]
        for _ in [:(← read).size] do
          if !(← eat op) then break
          terms := terms.push (← expression fuel nesting (prec+1))
        e := balance (infixName op) terms
      else e := .call (infixName op) none [e,right]
    return e

public def parse (text : String) : Except String Expr := do
  let stream ← tokenize text
  let (tree, i) ← (expression 1750 1 1 stream).run 0
  let (_, .eof) := stream.getD i (0,.eof) | throw s!"at {(stream.getD i (0,.eof)).1}: unexpected token"
  -- CEL-Go also checks the recursive visitor, which counts binary,
  -- conditional and member nodes but not the balanced logical operators.
  let nesting := fold (fun e ns =>
    ns.foldl max 0 + match e with
      | .select .. | .call _ (some _) _ => 1
      | .call op none _ => if ["_?_:_", "_[_]", "_==_", "_!=_", "_<_", "_>_", "_<=_",
          "_>=_", "@in", "_+_", "_-_", "_*_", "_/_", "_%_"].contains op then 1 else 0
      | _ => 0) tree
  if nesting > 250 then throw "CEL recursion limit exceeded"
  return tree

end Protovalidate.Codegen.CEL
