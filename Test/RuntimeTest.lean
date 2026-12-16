import Std
import Protovalidate.Cel

/-!
Runtime semantics of the Cel shims: the regex engine, protovalidate's
string-format grammars, and timestamp/duration parsing and arithmetic.
Expectations mirror protovalidate's own library behavior.
-/

open Cel

def failures : IO.Ref (List String) → String → Bool → Bool → IO Unit :=
  fun ref label got want => do
    if got != want then ref.modify (label :: ·)

/-!
Guarded-translation shapes exactly as the generator emits them: propositions
over *runtime* values (function parameters), decided via the dependent-`ite`
`Decidable` instance. An out-of-range index, missing key, or overflowing
arithmetic must falsify the proposition — including under negation.
-/

def guardIdx (a : Array Int32) : Bool :=
  decide (if h : (a[0]?).isSome then (a[0]?).get h > 5 else False)

def guardIdxNeg (a : Array Int32) : Bool :=
  decide (if h : (a[0]?).isSome then ¬((a[0]?).get h > 5) else False)

def guardKey (m : Std.HashMap String String) : Bool :=
  decide (if h : (m["env"]?).isSome then (m["env"]?).get h = "prod" else False)

def guardKeyNe (m : Std.HashMap String String) : Bool :=
  decide (if h : (m["env"]?).isSome then (m["env"]?).get h ≠ "prod" else False)

def guardAdd (x : Int64) : Bool :=
  decide (if h : Cel.addOk x 1 then x + 1 > 0 else False)

def guardMul (x : Int64) : Bool :=
  decide (if h : Cel.mulOk x 2 then x * 2 = 42 else False)

def main : IO Unit := do
  let bad ← IO.mkRef ([] : List String)
  let ck := failures bad

  let unknown := Std.HashMap.ofList [(9, #[Protobuf.Encoding.ProtoVal.VARINT 42])]
  let d : Cel.Duration := { seconds := 1, «Unknown.Fields» := unknown }
  let t : Cel.Timestamp := { seconds := 1, «Unknown.Fields» := unknown }
  ck "duration equality ignores unknown fields" (d == Cel.Duration.mk 1 0) true
  ck "duration inequality observes nanos" (d != Cel.Duration.mk 1 1) true
  ck "timestamp equality ignores unknown fields" (t == Cel.Timestamp.mk 1 0) true
  ck "timestamp inequality observes nanos" (t != Cel.Timestamp.mk 1 1) true

  let xs := #["a", "b"]
  ck "dynamic double position" (Cel.Numeric.lookup? xs (Cel.Numeric.ofFloat 0.0) == some "a") true
  ck "dynamic unsigned position" (Cel.Numeric.lookup? xs (.unsigned 1) == some "b") true
  for idx in [0.5, -1.0, Float.ofBits 0x7ff0000000000000, Float.ofBits 0x7ff8000000000001] do
    ck "invalid dynamic double position" (Cel.Numeric.lookup? xs (Cel.Numeric.ofFloat idx)).isNone true
  ck "unsigned position overflows int64" (Cel.Numeric.listIndex? (.unsigned (2^63))).isNone true
  ck "double position overflows int64" (Cel.Numeric.listIndex? (.double 0x43e0000000000000)).isNone true

  -- regex (Cel.regexMatch = RE2 PartialMatch semantics)
  ck "re: search" (regexMatch "hello world" "world") true
  ck "re: anchored" (regexMatch "say hello" "^hello") false
  ck "re: class" (regexMatch "user_42" "^[a-z0-9_]+$") true
  ck "re: class neg" (regexMatch "User_42" "^[a-z0-9_]+$") false
  ck "re: perl" (regexMatch "a1 b2" "\\w\\d\\s\\w\\d") true
  ck "re: alt" (regexMatch "dog" "^(cat|dog)$") true
  ck "re: leading zero literal" (regexMatch "x{02}" "^(cat|x{02}|dog)$") true
  ck "re: leading zero no repeat" (regexMatch "xx" "^(cat|x{02}|dog)$") false
  ck "re: leading zero open" (regexMatch "a{02,}" "^a{02,}$") true
  ck "re: leading zero high" (regexMatch "a{1,02}" "^a{1,02}$") true
  ck "re: malformed counts" (regexMatch "a{2b{,3}c{1,x}" "^a{2b{,3}c{1,x}$") true
  ck "re: single zero" (regexMatch "cc" "^a{0}b{0,1}c{0,}$") true
  ck "re: non-greedy" (regexMatch "abbbb" "^a{1,2}?b{3,}?$") true
  ck "re: bound" (regexMatch "aaa" "^a{2,3}$") true
  ck "re: bound over" (regexMatch "aaaa" "^a{2,3}$") false
  ck "re: dot no nl" (regexMatch "a\n" "^a.$") false
  ck "re: uuid" (regexMatch "550e8400-e29b-41d4-a716-446655440000"
    "^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$") true
  ck "re: pathological terminates" (regexMatch "aaaaaaaaaaaaaaaaaaaac" "(a*)*b$") false
  ck "re: folded literal brace" (regexMatch "a{2" "[Aa]{2") true
  ck "re: unrelated alternative" (regexMatch "a{2" "B.|[Aa]{2") true
  ck "re: mixed folding" (regexMatch "a{2" "A.|[Aa]{2") false
  for pattern in ["A.|[Aa]{2", "[Aa]x|A.", "A.|[aA]x", "A.|(?:A|a)x",
      "A{2}.|[Aa]{2,2}x", "pA.|p[Aa]x", "Δ.|[δΔ]x", "[A].|[\\x41-\\x41a]x",
      "A.|[^\\x00-@B-\\x60b-\\x{10ffff}]x"] do
    ck s!"re acc: mixed folding {pattern}" (Cel.Regex.accepts pattern) false
  ck "re: invalid pattern" (regexMatch "x" "(?i)x") false

  -- regex acceptance (mirrors the Go subset check in celtolean/regexcheck.go;
  -- keep this list in sync with TestRegexAccepted)
  ck "re acc: literal" (Cel.Regex.accepts "abc") true
  ck "re acc: class range esc" (Cel.Regex.accepts "^[a-z0-9_.\\-]+$") true
  ck "re acc: perl classes" (Cel.Regex.accepts "\\d\\D\\w\\W\\s\\S") true
  ck "re acc: hex escapes" (Cel.Regex.accepts "\\x41\\x{1F600}") true
  ck "re acc: bounds" (Cel.Regex.accepts "a{2}b{3,}c{4,5}") true
  ck "re acc: groups alt" (Cel.Regex.accepts "(?:ab|cd)+(e|f)?") true
  ck "re acc: literal brace" (Cel.Regex.accepts "a{b") true
  ck "re acc: class lead bracket" (Cel.Regex.accepts "[]a]") true
  ck "re acc: trailing dash" (Cel.Regex.accepts "[a-]") true
  ck "re acc: flags" (Cel.Regex.accepts "(?i)x") false
  ck "re acc: word boundary" (Cel.Regex.accepts "\\bx") false
  ck "re acc: named group" (Cel.Regex.accepts "(?P<n>x)") false
  ck "re acc: posix class" (Cel.Regex.accepts "[[:alpha:]]") false
  ck "re acc: mixed posix class" (Cel.Regex.accepts "[^a[:digit:]]") false
  ck "re acc: octal escape" (Cel.Regex.accepts "\\012") false
  ck "re acc: empty hex escape" (Cel.Regex.accepts "\\x{}z") false
  ck "re acc: reversed range" (Cel.Regex.accepts "[z-a]") false
  ck "re acc: bracket range" (Cel.Regex.accepts "[]-a]") false
  ck "re acc: missing operand" (Cel.Regex.accepts "{2}") false
  ck "re acc: stacked" (Cel.Regex.accepts "a{2}{3}") false
  ck "re acc: nested at limit" (Cel.Regex.accepts "(a{50}){20}") true
  ck "re acc: nested over limit" (Cel.Regex.accepts "(a{50}){21}") false
  -- Lean retains branches that Go can merge into a single character.
  let unmerged := "(?:(?:" ++ String.join (List.replicate 1678 "a|") ++ "a){500}){2}"
  ck "re acc: unmerged program too large" (Cel.Regex.accepts unmerged) false
  let nested := fun (n : Nat) (body : String) =>
    String.ofList (List.replicate n '(') ++ body ++ String.ofList (List.replicate n ')')
  for body in ["a|b|(?:a|b|zz)", "(?:zz|a|b)|a|b", "[ab]|(?:(?:a|b)|zz)",
      "a|b|(?:a|b|(?:a|b|zz))"] do
    ck s!"re acc: merged alternatives {body}" (Cel.Regex.accepts (nested 998 body)) false
  ck "re acc: merged within limit" (Cel.Regex.accepts (nested 994 "a|b|(?:a|b|zz)")) true
  ck "re acc: factored within limit" (Cel.Regex.accepts (nested 985 ".....x|.....y")) true
  ck "re acc: factored dots" (Cel.Regex.accepts (nested 995 ".....x|.....y")) false
  ck "re acc: longer factored run" (Cel.Regex.accepts (nested 990 "..........x|..........y")) false
  ck "re acc: nested factored alternatives"
    (Cel.Regex.accepts (nested 987 "..........x|..........y|.....z|.z|z")) false
  let fixed := String.join (List.replicate 8 ".{2}")
  ck "re acc: factored fixed repeats" (Cel.Regex.accepts (nested 991 (fixed ++ "x|" ++ fixed ++ "y"))) false
  ck "re acc: zero nested inside" (Cel.Regex.accepts "((a{0}){500}){3}") false
  ck "re acc: zero nested outside" (Cel.Regex.accepts "((a{500}){0}){3}") true
  ck "re acc: big bound" (Cel.Regex.accepts "a{513}") false
  ck "re acc: bad bounds" (Cel.Regex.accepts "a{3,2}") false
  ck "re acc: unterminated class" (Cel.Regex.accepts "[abc") false
  ck "re acc: unterminated group" (Cel.Regex.accepts "(ab") false
  ck "re acc: stray paren" (Cel.Regex.accepts "ab)") false
  ck "re acc: trailing backslash" (Cel.Regex.accepts "ab\\") false
  ck "re acc: bad escape" (Cel.Regex.accepts "\\q") false
  ck "re acc: lone quantifier" (Cel.Regex.accepts "*a") false

  -- CEL arithmetic error side-conditions (overflow ⇒ rule fails)
  ck "arith: i64 add max" (Cel.addOk (9223372036854775807 : Int64) 1) false
  ck "arith: i64 add ok" (Cel.addOk (9223372036854775806 : Int64) 1) true
  ck "arith: i64 sub min" (Cel.subOk (-9223372036854775808 : Int64) 1) false
  ck "arith: i64 mul over" (Cel.mulOk (4611686018427387904 : Int64) 2) false
  ck "arith: i64 neg min" (Cel.negOk (-9223372036854775808 : Int64)) false
  ck "arith: i64 neg ok" (Cel.negOk (-9223372036854775807 : Int64)) true
  ck "arith: duration neg min" (Cel.negOk (Cel.Duration.mk (-9223372036) (-854775808))) false
  ck "arith: u64 sub under" (Cel.subOk (0 : UInt64) 1) false
  ck "arith: u64 add max" (Cel.addOk (18446744073709551615 : UInt64) 1) false
  ck "arith: u64 mul ok" (Cel.mulOk (3 : UInt64) 5) true
  ck "arith: i32 mul over" (Cel.mulOk (2000000000 : Int32) 2) false
  ck "arith: i32 add ok" (Cel.addOk (2147483646 : Int32) 1) true
  ck "arith: u32 add over" (Cel.addOk (4294967295 : UInt32) 1) false
  ck "arith: nat sub under" (Cel.subOk (0 : Nat) 1) false
  ck "arith: nat sub ok" (Cel.subOk (1 : Nat) 1) true
  ck "arith: string concat total" (Cel.addOk "a" "b") true

  -- guarded translations decide with CEL error semantics: an out-of-range
  -- index or overflowing arithmetic falsifies the guarded proposition
  ck "guard: index in range" (guardIdx #[7, 8]) true
  ck "guard: index oob fails" (guardIdx #[]) false
  ck "guard: index oob fails under negation" (guardIdxNeg #[]) false
  ck "guard: index negation in range" (guardIdxNeg #[3]) true
  ck "guard: map key present" (guardKey (Std.HashMap.ofList [("env", "prod")])) true
  ck "guard: map key missing fails" (guardKey (Std.HashMap.ofList [])) false
  ck "guard: map key missing fails under ne" (guardKeyNe (Std.HashMap.ofList [])) false
  ck "guard: overflow falsifies" (guardAdd 9223372036854775807) false
  ck "guard: in-range arithmetic exact" (guardMul 21) true

  -- Shortest decimal strings around a power of two with asymmetric spacing.
  ck "decimal: predecessor of 2^89" (Decimal.formatBits 0x457fffffffffffff == "6.189700196426901e+26") true
  ck "decimal: 2^89" (Decimal.formatBits 0x4580000000000000 == "6.189700196426902e+26") true
  ck "decimal: successor of 2^89" (Decimal.formatBits 0x4580000000000001 == "6.189700196426903e+26") true
  ck "decimal: 2^-1074" (Decimal.formatBits 1 == "5e-324") true
  ck "decimal: 2^-1022" (Decimal.formatBits 0x0010000000000000 == "2.2250738585072014e-308") true

  ck "double: exact midpoint rounds down to even"
    (Decimal.parseBits? "0x1.00000000000008p0" == some 0x3ff0000000000000) true
  ck "double: exact midpoint rounds up to even"
    (Decimal.parseBits? "0x1.00000000000018p0" == some 0x3ff0000000000002) true
  ck "double: negative underflow" (Decimal.parseBits? "-0x1p-1075" == some 0x8000000000000000) true
  ck "double: rounded overflow" (Cel.toDoubleOk "0x1.fffffffffffff8p1023") false
  ck "double: invalid separator" (Cel.toDoubleOk "1._5") false

  -- hostnames / emails
  ck "hostname" "example.com".isHostname true
  -- One trailing dot is the DNS root and is accepted; two are not.
  ck "hostname trailing dot" "example.com.".isHostname true
  ck "hostname double trailing dot" "example.com..".isHostname false
  ck "hostname hyphens" "-bad.com".isHostname false
  ck "hostname numeric tld" "abc.123".isHostname false
  ck "email" "simple@example.com".isEmail true
  ck "email plus" "x+y_z@sub.example.com".isEmail true
  ck "email no at" "no-at-sign".isEmail false
  -- protovalidate's email grammar is the HTML standard's, not RFC 5322's:
  -- dots are ordinary local-part characters and a numeric TLD is fine.
  ck "email dot lead" ".lead@example.com".isEmail true
  ck "email numeric tld" "a@0.1.2.3".isEmail true
  ck "email bad domain" "a@-bad.com".isEmail false
  ck "email two ats" "a@b@example.com".isEmail false

  -- ips / prefixes / host-and-port
  ck "ipv4" ("192.168.0.1".isIp 4) true
  ck "ipv4 leading zero" ("01.2.3.4".isIp 4) false
  ck "ipv6 compressed" ("2001:db8::8a2e:370:7334".isIp 6) true
  ck "ipv6 v4 tail" ("::ffff:192.168.0.1".isIp 6) true
  ck "ipv6 uncompressed v4 tail" ("1:2:3:4:5:6:192.0.2.1".isIp 6) true
  ck "ipv6 v4 before compression" ("192.0.2.1::1".isIp 6) false
  ck "ipv6 v4 before trailing compression" ("2001:db8:192.0.2.1::".isIp 6) false
  ck "ipv6 v4 before final group" ("::192.0.2.1:1".isIp 6) false
  ck "ipv6 double comp" ("1::2::3".isIp 6) false
  ck "ip any" ("::1".isIp) true
  -- RFC 4007 zone identifiers: any non-empty suffix after '%'.
  ck "ipv6 zone id" ("fe80::1%en0".isIp 6) true
  ck "ipv6 empty zone id" ("fe80::1%".isIp 6) false
  ck "prefix strict ok" ("192.168.0.0/24".isIpPrefix 4 true) true
  ck "prefix strict host bits" ("192.168.0.1/24".isIpPrefix 4 true) false
  ck "prefix loose" ("192.168.0.1/24".isIpPrefix 4 false) true
  ck "prefix len over" ("10.0.0.0/33".isIpPrefix 4 false) false
  -- A prefix admits no zone identifier.
  ck "prefix zone id" ("fe80::1%en0/64".isIpPrefix 6 false) false
  ck "hostport" ("example.com:8080".isHostAndPort true) true
  ck "hostport required" ("example.com".isHostAndPort true) false
  ck "hostport v6" ("[::1]:80".isHostAndPort true) true
  ck "hostport v6 zone" ("[::1%en0]:80".isHostAndPort true) true
  ck "hostport big port" ("example.com:99999".isHostAndPort true) false
  -- Separators are found from the right: the zone eats the inner ']'.
  ck "hostport v6 zone bracket" ("[::0%00]]".isHostAndPort false) true

  -- uris
  ck "uri" "https://example.com/path?q=1#frag".isUri true
  ck "uri urn" "urn:isbn:0451450523".isUri true
  ck "uri relative not abs" "//host/path".isUri false
  ck "uri bad pct" "https://example.com/%zz".isUri false
  -- IP-literal alternatives: IPvFuture and RFC 6874 zone identifiers.
  ck "uri ipvfuture" "https://[v7.host:x]".isUri true
  ck "uri ipv6 zone" "https://[::1%25eth0]".isUri true
  ck "uri ipv6 bare zone" "https://[::1%eth0]".isUri false
  -- Percent-encoding in a host must spell a UTF-8 sequence.
  ck "uri host pct utf8" "https://foo%c3%96".isUri true
  ck "uri host pct bad utf8" "https://foo%c3x%96".isUri false
  ck "uriref relative" "./relative/path".isUriRef true
  ck "uriref frag" "#frag".isUriRef true
  ck "uriref space" "a b".isUriRef false

  -- time
  ck "ts parse" ((Timestamp.parse? "2030-01-01T00:00:00Z").map (·.seconds) == some 1893456000) true
  ck "ts offset" ((Timestamp.parse? "2024-02-29T12:30:45.123456789+05:30").map (·.seconds) == some 1709190045) true
  ck "ts not leap" (Timestamp.parse? "2023-02-29T00:00:00Z").isSome false
  ck "dur parse" ((Duration.parse? "1h2m3.5s").map (fun d => (d.seconds, d.nanos)) == some (3723, 500000000)) true
  ck "dur negative" ((Duration.parse? "-300ms").map (·.nanos) == some (-300000000)) true
  let nanos := fun s => (Duration.parse? s).map (·.toTotalNanos)
  ck "dur max" (nanos "9223372036854775807ns" == some 9223372036854775807) true
  ck "dur max truncated" (nanos "9223372036854775807.4ns" == some 9223372036854775807) true
  ck "dur max rounded overflow" (nanos "9223372036854775807.99999999999999999ns").isSome false
  ck "dur min" (nanos "-9223372036854775808ns" == some (-9223372036854775808)) true
  ck "dur min rounded overflow" (nanos "-9223372036854775808.99999999999999999ns").isSome false
  ck "dur unit divided before multiplication" (nanos "0.00000000005000m" == some 2) true
  ck "dur fractional precision cutoff" (nanos "0.016000000000000000000024s" == some 15999999) true
  ck "dur uint64 sum" (nanos "9223372036854775808ns9223372036854775808ns" == some 0) true
  -- dyn(duration(dyn('9223372036854775807.99999999999999999ns'))) != null
  ck "dur dynamic overflow vs null"
    (decide (if Cel.durationOk "9223372036854775807.99999999999999999ns" then True else False)) false
  ck "ts sub" ((timestamp "2030-01-02T00:00:00Z" - timestamp "2030-01-01T00:00:00Z") == duration "24h") true
  let epoch := Timestamp.mk 0 0
  ck "ts sub duration negation overflow" (Cel.subOk epoch (duration "-9223372036854775808ns")) false
  ck "ts diff whole seconds overflow" (Cel.subOk (Timestamp.mk 9223372037 0) (Timestamp.mk 0 145224193)) false
  ck "ts diff max" (Cel.subOk (Timestamp.mk 9223372036 854775807) epoch) true
  ck "ts diff min" (Cel.subOk (Timestamp.mk (-9223372036) 0) (Timestamp.mk 0 854775808)) true
  ck "ts add" ((timestamp "2030-01-01T00:00:00Z" + duration "48h") == timestamp "2030-01-03T00:00:00Z") true
  ck "dur total hours" ((duration "26h30m").getHours == 26) true

  -- refinement-style props decide at runtime
  ck "decide prop" (decide (Cel.contains "hello world" "lo w" ∧ "a@b.co".isEmail)) true

  let failed ← bad.get
  if failed.isEmpty then
    IO.println "all runtime assertions passed"
  else do
    for f in failed do IO.eprintln s!"FAIL {f}"
    throw (IO.userError s!"{failed.length} runtime assertions failed")
