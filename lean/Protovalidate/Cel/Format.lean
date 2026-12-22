module

public import CommonUtils.Codecs.Hex
public import CommonUtils.Net.Cidr
public import CommonUtils.Net.Host
public import CommonUtils.Net.Ip
public import CommonUtils.Text.Utf8

/-!
protovalidate's string-format predicates (email, hostname, IP, URI, ...),
following the grammars its CEL extensions implement. All checks are
ASCII-oriented, matching protovalidate (no IDN support).
-/

@[expose] public section

namespace Cel.Format

open CommonUtils

/-! ## Hostnames (RFC 1034 preferred syntax, protovalidate profile) -/

def isHostnameLabel (label : String) : Bool := Net.isHostnameLabel label

/-- The 253-character limit includes the optional trailing dot. -/
def isHostname (s : String) : Bool := Net.isHostname s

/-! ## IP addresses -/

/-- Strict IPv4 octet: 1-3 digits, no leading zeros, ≤ 255. -/
def ipv4Octet? (part : String) : Option Nat :=
  Net.Ipv4.parseOctet? part.toList

/-- Keep the `String.splitOn` shape checked by `ipv4Value?_length`. -/
def ipv4Value? (s : String) : Option Nat := do
  let parts := s.splitOn "."
  if parts.length != 4 then none
  else
    parts.foldlM (fun acc p => (ipv4Octet? p).map (acc * 256 + ·)) 0

def isIpv4 (s : String) : Bool := (ipv4Value? s).isSome

def hexGroup? (part : String) : Option Nat := Net.Ipv6.parseHextet? part

def ipv6Groups? (piece : String) : Option (List Nat) :=
  Net.Ipv6.parseGroups? piece true

/-- IPv6 as a 128-bit value, without a zone identifier. -/
def ipv6Value? (s : String) : Option Nat :=
  (Net.Ipv6.parseBits? s).map (·.toNat)

/-- IPv6 in RFC 4291 text form, without a zone identifier, as required for
address prefixes and URI IP-literals. -/
def isIpv6Addr (s : String) : Bool := (ipv6Value? s).isSome

/-- CEL accepts any nonempty suffix after the first `%` as a zone. -/
def stripZoneId (s : String) : Option String :=
  match s.toList.findIdx? (· == '%') with
  | none => some s
  | some i => if i + 1 < s.length then some (String.ofList (s.toList.take i)) else none

/-- IPv6 as CEL's `isIp(…, 6)` accepts it: RFC 4291 text form with an optional
RFC 4007 zone identifier. -/
def isIpv6 (s : String) : Bool :=
  match stripZoneId s with
  | none => false
  | some addr => isIpv6Addr addr

def isIp (s : String) (version : Int := 0) : Bool :=
  if version == 4 then isIpv4 s
  else if version == 6 then isIpv6 s
  else if version == 0 then isIpv4 s || isIpv6 s
  else false

/-- Strict prefixes must have all host bits clear. -/
def isIpPrefix (s : String) (version : Int := 0) (strict : Bool := false) : Bool :=
  (Net.parseCidr? s).any fun p =>
    let family : Int := match p with
      | .v4 _ => 4
      | .v6 _ => 6
    (version == 0 || version == family) && (!strict || Net.canonical p == p)

/-! ## Email (HTML living standard, as protovalidate defines it) -/

/-- Local-part character. protovalidate follows the HTML standard's email
definition, which willfully deviates from RFC 5322: the local part is
`[a-zA-Z0-9.!#$%&'*+/=?^_`{|}~-]+`, so `.` is an ordinary character (leading,
trailing and repeated dots are all accepted), there is no quoted form, and
there is no length limit on either part or on the address as a whole. -/
def isEmailLocalChar (c : Char) : Bool :=
  c.isAlphanum ||
    c == '.' || c == '!' || c == '#' || c == '$' || c == '%' || c == '&' ||
    c == '\'' || c == '*' || c == '+' || c == '-' || c == '/' || c == '=' ||
    c == '?' || c == '^' || c == '_' || c == '`' || c == '{' || c == '|' ||
    c == '}' || c == '~'

/-- Email domains allow a numeric final label and forbid a trailing dot. -/
def isEmailDomainLabel (label : String) : Bool := isHostnameLabel label

/-- Email: `local@domain`, exactly one `@` (it is in neither character set). -/
def isEmail (s : String) : Bool :=
  match s.splitOn "@" with
  | [localPart, domain] =>
    !localPart.isEmpty && localPart.toList.all isEmailLocalChar &&
      (domain.splitOn ".").all isEmailDomainLabel
  | _ => false

/-! ## Host and port -/

/-- CEL disallows leading zeros in ports. -/
def isPort (s : String) : Bool :=
  (s == "0" || !s.startsWith '0') && (Net.parsePort? s).isSome

/-- Code-point index of the last occurrence of `c` in `s`. -/
def lastIndexOf? (s : String) (c : Char) : Option Nat :=
  let cs := s.toList
  (cs.reverse.findIdx? (· == c)).map (fun i => cs.length - 1 - i)

/-- `host[:port]` where host is a hostname, IPv4, or bracketed IPv6.

Both separators are located from the *right*, as protovalidate does: the
bracketed form ends at the last `]` and the port begins at the last `:`. That
is observable — in `[::0%00]]` the zone identifier swallows the first `]`. -/
def isHostAndPort (s : String) (portRequired : Bool) : Bool :=
  if s.isEmpty then false
  else
    let cs := s.toList
    let colon? := lastIndexOf? s ':'
    if s.startsWith "[" then
      match lastIndexOf? s ']' with
      | none => false
      | some e =>
        let inner := String.ofList ((cs.take e).drop 1)
        if e + 1 == cs.length then !portRequired && isIpv6 inner
        else if colon? == some (e + 1) then
          isIpv6 inner && isPort (String.ofList (cs.drop (e + 2)))
        else false
    else
      match colon? with
      | none => !portRequired && (isHostname s || isIpv4 s)
      | some i =>
        let host := String.ofList (cs.take i)
        (isHostname host || isIpv4 host) && isPort (String.ofList (cs.drop (i + 1)))

/-! ## URIs (RFC 3986) -/

def isUnreserved (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~'

def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
    c == '*' || c == '+' || c == ',' || c == ';' || c == '='

def isHexDigit (c : Char) : Bool := (Codecs.Hex.nibbleVal? c).isSome

/-- Validate a run of characters allowing pct-encoding: every char satisfies
`ok`, or begins a valid `%HH` triple. -/
def pctOk (ok : Char → Bool) : List Char → Bool
  | [] => true
  | '%' :: h1 :: h2 :: rest => isHexDigit h1 && isHexDigit h2 && pctOk ok rest
  | '%' :: _ => false
  | c :: rest => ok c && pctOk ok rest

def isPchar (c : Char) : Bool := isUnreserved c || isSubDelim c || c == ':' || c == '@'

/-! ### Percent-encoded hosts must encode UTF-8

RFC 3986: "URI producing applications must not use percent-encoding in host
unless it is used to represent a UTF-8 character sequence." protovalidate
enforces this, so `foo%c3x%96` (a truncated two-byte sequence) is not a valid
host even though every triple is syntactically well-formed. -/

def hexValue (c : Char) : Nat := (Codecs.Hex.nibbleVal? c).getD 0

/-- Percent-decode to bytes. Non-`%` characters are ASCII here (everything else
is rejected by the host character classes), so a code point is a byte. -/
def pctDecode : List Char → List UInt8
  | [] => []
  | '%' :: h1 :: h2 :: rest => (hexValue h1 * 16 + hexValue h2).toUInt8 :: pctDecode rest
  | c :: rest => c.toNat.toUInt8 :: pctDecode rest

/-- UTF-8 continuation byte. -/
def isCont (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xbf

def utf8Valid (bs : List UInt8) : Bool := Text.Utf8.validate bs.toByteArray

def isSchemeOk (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => c.isAlpha && rest.all (fun x => x.isAlphanum || x == '+' || x == '-' || x == '.')

def isUserinfoOk (s : String) : Bool :=
  pctOk (fun c => isUnreserved c || isSubDelim c || c == ':') s.toList

/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isIpvFuture (s : String) : Bool :=
  match s.toList with
  | 'v' :: rest =>
    let hex := rest.takeWhile isHexDigit
    match rest.dropWhile isHexDigit with
    | '.' :: body =>
      !hex.isEmpty && !body.isEmpty &&
        body.all (fun c => isUnreserved c || isSubDelim c || c == ':')
    | _ => false
  | _ => false

/-- `ZoneID = 1*( unreserved / pct-encoded )` (RFC 6874). -/
def isZoneId (s : String) : Bool := !s.isEmpty && pctOk isUnreserved s.toList

/-- `IPv6addrz = IPv6address "%25" ZoneID` (RFC 6874). Inside a URI the zone
separator is percent-encoded, unlike the bare `%` `isIp` accepts; the address
part holds no `%`, so the first one starts the zone. -/
def isIpv6Addrz (s : String) : Bool :=
  let cs := s.toList
  match cs.findIdx? (· == '%') with
  | none => false
  | some i =>
    match cs.drop i with
    | '%' :: '2' :: '5' :: zone =>
      isIpv6Addr (String.ofList (cs.take i)) && isZoneId (String.ofList zone)
    | _ => false

/-- reg-name / IP-literal / IPv4 host of an authority. -/
def isUriHost (s : String) : Bool :=
  (if s.startsWith "[" && s.endsWith "]" then
      -- IP-literal = "[" ( IPv6address / IPv6addrz / IPvFuture ) "]"
      let inner := ((s.drop 1).toString.dropEnd 1).toString
      isIpv6Addr inner || isIpv6Addrz inner || isIpvFuture inner
    else
      pctOk (fun c => isUnreserved c || isSubDelim c) s.toList) &&
    (!s.toList.contains '%' || utf8Valid (pctDecode s.toList))

def isAuthorityOk (s : String) : Bool :=
  -- userinfo@ split at the LAST '@' (userinfo may contain none, host cannot
  -- contain '@').
  let (userinfo?, hostport) :=
    match s.splitOn "@" with
    | [hp] => (none, hp)
    | parts =>
      let host := parts.getLast!
      (some (String.intercalate "@" (parts.dropLast)), host)
  let uiOk := match userinfo? with
    | some ui => isUserinfoOk ui
    | none => true
  let hostOk :=
    if hostport.startsWith "[" then
      match hostport.splitOn "]" with
      | [inner, rest] =>
        isUriHost (inner ++ "]") &&
          (rest.isEmpty || rest.startsWith ":" && (rest.drop 1).toString.toList.all Char.isDigit)
      | _ => false
    else
      match hostport.splitOn ":" with
      | [host] => isUriHost host
      | [host, port] => isUriHost host && port.toList.all Char.isDigit
      | _ => false
  uiOk && hostOk

def isSegmentOk (s : String) : Bool := pctOk isPchar s.toList

/-- path-abempty: segments after an authority (each may be empty). -/
def isPathAbemptyOk (s : String) : Bool :=
  s.isEmpty || (s.startsWith "/" && ((s.drop 1).toString.splitOn "/").all isSegmentOk)

def isQueryOk (s : String) : Bool :=
  pctOk (fun c => isPchar c || c == '/' || c == '?') s.toList

/-- Split off `#fragment` and `?query` (in that order), validating both. -/
def splitQueryFragment (s : String) : Option String :=
  let (beforeFrag, fragOk) :=
    match s.splitOn "#" with
    | [x] => (x, true)
    | x :: rest => (x, isQueryOk (String.intercalate "#" rest) && !(String.intercalate "#" rest).toList.contains '#')
    | [] => ("", false)
  if !fragOk then none
  else
    match beforeFrag.splitOn "?" with
    | [x] => some x
    | x :: rest => if isQueryOk (String.intercalate "?" rest) then some x else none
    | [] => none

/-- hier-part / relative-part: authority + path, or standalone path. -/
def isHierOk (s : String) (allowColonInFirstSegment : Bool) : Bool :=
  if s.startsWith "//" then
    let rest := (s.drop 2).toString
    match rest.toList.findIdx? (· == '/') with
    | some i =>
      let auth := String.ofList (rest.toList.take i)
      let path := String.ofList (rest.toList.drop i)
      isAuthorityOk auth && isPathAbemptyOk path
    | none => isAuthorityOk rest
  else if s.isEmpty then true
  else
    let segs := s.splitOn "/"
    segs.all isSegmentOk &&
      (allowColonInFirstSegment ||
        match segs with
        | first :: _ => !first.toList.contains ':'
        | [] => true)

/-- RFC 3986 absolute URI (scheme required; fragment allowed, matching
protovalidate). -/
def isUri (s : String) : Bool :=
  match splitQueryFragment s with
  | none => false
  | some beforeQuery =>
    match beforeQuery.splitOn ":" with
    | scheme :: rest =>
      !rest.isEmpty && isSchemeOk scheme &&
        isHierOk (String.intercalate ":" rest) true
    | [] => false

/-- RFC 3986 URI-reference: a URI or a relative reference. -/
def isUriRef (s : String) : Bool :=
  isUri s ||
    match splitQueryFragment s with
    | none => false
    | some beforeQuery => isHierOk beforeQuery false

end Cel.Format
