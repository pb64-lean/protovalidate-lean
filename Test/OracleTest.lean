import Lean.Data.Json
import Protovalidate.Cel

/- The development oracle checks the CEL outcomes and supplies independent
labels for regex, shortest-decimal formatting and integer conversions. -/

private def decode [Lean.FromJson α] (line : String) : IO α :=
  IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)

def main (args : List String) : IO Unit := do
  let [tool,fixture] := args | throw (IO.userError "expected reference executable and CEL corpus")
  let result ← IO.Process.output {cmd := tool, args := #[fixture]}
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let [inputs,regexes,mixed,doubles,integers,singles] := result.stdout.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "invalid oracle output")
  let xs : Array String ← decode inputs
  let cases : Array (String × Option (Array Bool)) ← decode regexes
  let fp : Array (UInt64 × String) ← decode doubles
  let ns : Array (UInt64 × UInt64) ← decode integers
  let sp : Array (Nat × String) ← decode singles
  unless (xs.size,cases.size,fp.size,ns.size,sp.size) == (20,60,2655,527,1369) do
    throw (IO.userError "oracle corpus sizes changed")
  let pattern := "A.|[Aa]{2"
  unless !Cel.Regex.accepts pattern && Cel.regexMatch "a{2" pattern == (← decode mixed) do
    throw (IO.userError "mixed case folding mismatch")
  for (p,want) in cases do
    let got := (Cel.Regex.compile p).toOption.map fun (prog,entry) => xs.map (Cel.Regex.search prog entry)
    unless got == want && Cel.Regex.accepts p == want.isSome do
      throw (IO.userError s!"Go regex mismatch {p.take 80}")
  for (bits,s) in fp do
    let parsed := if s == "NaN" then 0x7ff8000000000000 else bits
    unless Cel.toString (Float.ofBits bits) == s && Cel.Decimal.parseBits? s == some parsed do
      throw (IO.userError s!"binary64 {bits} disagrees with CEL-Go {s}")
  for (bits,s) in sp do
    unless Cel.Decimal.formatBits32 bits.toUInt32 == s do
      throw (IO.userError s!"binary32 {bits} disagrees with Go {s}")
  for (n,bits) in ns do
    unless Cel.Numeric.integerBits false n.toNat == bits && n.toFloat.toBits == bits &&
        (n == 0 || Cel.Numeric.integerBits true n.toNat == (bits ^^^ 0x8000000000000000)) do
      throw (IO.userError s!"integer conversion {n}")
  IO.println "Matched 313 CEL outcomes, 60 Go regex cases, 4,024 decimals and 527 integers"
