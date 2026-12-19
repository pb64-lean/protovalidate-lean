import Lean
import Protovalidate.Cel
import Protovalidate.Codegen.CelParser

/- Check the upstream format examples during compilation. The TSV uses
quoted literals, including control characters and embedded whitespace. -/

private def predicate (key s : String) : Option Bool := do
  let boolean := fun v => if v == "true" then some true else if v == "false" then some false else none
  match key.splitOn ":" with
  | ["address"] => return s.isHostname || s.isIp
  | ["email"] => return s.isEmail
  | ["hostname"] => return s.isHostname
  | ["uri"] => return s.isUri
  | ["uri_ref"] => return s.isUriRef
  | ["host_and_port",flag] => return s.isHostAndPort (← boolean flag)
  | ["ip"] => return s.isIp
  | ["ip",v] => return s.isIp (← v.toInt?)
  | ["ip_prefix"] => return s.isIpPrefix
  | ["ip_prefix",v] =>
    if let some strict := boolean v then return s.isIpPrefix 0 strict
    return s.isIpPrefix (← v.toInt?)
  | ["ip_prefix",v,flag] => return s.isIpPrefix (← v.toInt?) (← boolean flag)
  | ["tuuid"] => return Cel.regexMatch s "^[0-9a-fA-F]{32}$"
  | ["uuid"] => return Cel.regexMatch s "^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$"
  | _ => none

run_cmd do
  let file := (← IO.getEnv "PV_FORMATS").getD "Test/format_corpus.tsv"
  let mut count : Nat := 0
  for row in ← IO.FS.lines file do
    if row.startsWith "#" || row.trimAscii.isEmpty then continue
    let [key,want,literal,label] := row.splitOn "\t" | throwError "invalid format case {row}"
    let .ok (.literal (.string input)) := Protovalidate.Codegen.CEL.parse literal
      | throwError "invalid literal in {row}"
    let some got := predicate key input | throwError "invalid format {key}"
    if toString got != want then throwError "{key} {label} {literal}: expected {want}"
    count := count + 1
  unless count == 731 do throwError "expected 731 format checks, got {count}"
