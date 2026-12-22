import Lean.Data.Json
import Protovalidate.Codegen.Arguments
import Protovalidate.Codegen.Lower
import Protovalidate.Cel.Regex
import Protovalidate.Codegen.Source

open Protovalidate.Codegen.CEL

#guard Cel.Regex.accepts "^[a-z][a-z0-9-]*$"
#guard Cel.Regex.accepts "^(cat|dog)$"
#guard Cel.Regex.accepts "^a{2,3}\\d\\w\\s$"
#guard !Cel.Regex.accepts "(?i)x"
#guard !Cel.Regex.accepts "\\bword"
#guard !Cel.Regex.accepts "(?P<name>a)"
#guard !Cel.Regex.accepts "a{1000}"
#guard !Cel.Regex.accepts "[a-"
#guard Cel.regexMatchChecked "admin" "^admin$" matches .ok true
#guard Cel.regexMatchChecked "admin" "(?i)admin" matches .error _

-- Literal certificates reduce the admission check in the kernel, including
-- sorting overlapping ranges before complementing a negated class.
example : Cel.Regex.accepts "^[^a-z_]+$" = true := by decide +kernel
example : Cel.Regex.accepts "^[^d-hg-kab-cA-EA-Ya-z-]{1,9}$" = true := by decide +kernel
example : Cel.Regex.accepts "(?:[]-]|[abc\\t])" = true := by decide +kernel
example : Cel.Regex.accepts "^[^d-a]$" = false := by decide +kernel

-- A range spanning the surrogate gap and two separate scalars have
-- different sizes for CEL's mixed-folding check.
example : Cel.Regex.accepts "[\\x{D7FF}-\\x{E000}]a|\\x{D7FF}b" = true := by decide +kernel
example : Cel.Regex.accepts "[\\x{D7FF}\\x{E000}]a|\\x{D7FF}b" = false := by decide +kernel
example : Cel.Regex.accepts "[^\\x00-\\x{D7FE}\\x{E001}-\\x{10FFFF}]a|\\x{D7FF}b" = true := by
  decide +kernel

private def cases [Lean.FromJson α] (file : String) (expected : Nat)
    (check : α → Except String Unit) : IO Unit := do
  let mut count := 0
  let mut errors := 0
  for line in (← IO.FS.lines file) do
    count := count + 1
    if let .error why := Lean.Json.parse line >>= Lean.fromJson? >>= check then
      if errors < 80 then IO.eprintln s!"{file}:{count}: {why}"
      errors := errors + 1
  unless count == expected && errors == 0 do
    throw (IO.userError s!"{file}: {errors} errors among {count} rows (expected {expected})")
  IO.println s!"{file}: {count} passed"

private def parserCase (row : Array Lean.Json) : Except String Unit := do
  let input ← (row.getD 0 .null).getStr?
  let tree ← (row.getD 1 .null).getStr?
  let d ← (row.getD 2 .null).getNat?
  match parse input with
  | .error err => unless d == 0 do throw s!"{input}: {err}"
  | .ok e =>
    unless depth e == d && renderSource e == tree do
      throw s!"{input}: {renderSource e} (depth {depth e}), expected {tree} (depth {d})"

private def object (j : Lean.Json) (key : String) :=
  ((j.getObjVal? key >>= Lean.Json.getObj?).toOption.getD {}).toList

/-- Decode the old sparse PathAttrs convention only at the fixture boundary.
[] and [*] are aliases on arrays, but denote key and value for maps. -/
private def fields (attrs : List (String × String)) : Nat → List String → Ty
  | 0,_ => .unknown
  | n+1,ps => Id.run do
    let tag := (ps.findSome? (fun p => attrs.lookup p)).getD ""
    let deeper (s : String) := ps.map (· ++ s)
    let under (s : String) := ps.any fun p => attrs.any (·.1.startsWith (p ++ s))
    match tag with
    | "map" => return .map (fields attrs n (deeper "[]")) (fields attrs n (deeper "[*]"))
    | "option" => return .option .unknown
    | "message" | "messageField" => return .msg (String.intercalate "|" ps)
    | _ =>
      if let some t := Ty.fromKind? tag then return t
      if tag == "list" || tag == "array" || under "[]" || under "[*]" then
        let el := fields attrs n (deeper "[*]" ++ deeper "[]")
        if tag.isEmpty && !under "[]" then return .sparse el
        return .seq el (tag == "list")
      if under "." then return .msg (String.intercalate "|" ps)
      return .unknown

private def fixtureCtx (opts : Lean.Json) : Context := Id.run do
  let attrs := (object opts "PathAttrs").filterMap fun (k,v) =>
    v.getStr?.toOption.map (k,·)
  let keys := (object opts "ThisFields").map Prod.fst
  let view := fields attrs 10
  let root := if !keys.isEmpty then Ty.msg "$root"
              else if (view [""] == .unknown && !attrs.isEmpty) then Ty.msg ""
              else view [""]
  return { root, qualifiedOnly := !keys.isEmpty
           field := fun parent key => do
             if parent == "$root" && !keys.contains key then throw s!"unknown field {key}"
             let paths := (parent.splitOn "|").map fun p => if p.isEmpty || p == "$root" then key else p ++ "." ++ key
             return {ty := view paths, name := key} }

private def typesCase (row : Array Lean.Json) : Except String Unit := do
  let input ← (row.getD 1 .null).getStr?
  let expected ← (row.getD 3 .null).getStr?
  let opts := row.getD 2 .null
  let binder := (opts.getObjVal? "Var" >>= Lean.Json.getStr?).toOption.getD "x"
  match compile (fixtureCtx opts) input >>= (translate · binder) with
  | .error why => unless expected.isEmpty do throw s!"{input}: {why}"
  | .ok result =>
    if expected.isEmpty then throw s!"{input}: accepted as {result.code.ty}"
    let warnings := if input.contains "min_len" then 1 else 0
    unless result.warnings.length == warnings do throw s!"{input}: warnings {result.warnings}"
    unless result.form.label == expected do
      throw s!"{input}: got {result.form.label}, expected {expected}"

private def regexCase (row : Array Lean.Json) : Except String Unit := do
  let pattern ← (row.getD 0 .null).getStr?
  let accepted ← (row.getD 1 .null).getBool?
  if (Cel.Regex.Parser.parse pattern).isOk != accepted then
    throw s!"{pattern.take 64} expected {accepted}"

private def probes (row : Array Lean.Json) : Except String Unit := do
  let p ← (row.getD 0 .null).getStr?
  let labels ← (row.getD 1 .null).getArr?
  if labels.isEmpty || labels.size > 16 then throw "invalid probe count"
  let compiled := (Cel.Regex.compile p).toOption
  if p == "A.|[Aa]{2" then
    unless compiled.isNone && labels.size == 15 do throw "mixed folding must be rejected"
  else if compiled.isNone then throw s!"probe pattern rejected: {p}"
  let mut seen := #[]
  let mut work := 0
  for pair in labels do
    let input ← pair.getArrVal? 0 >>= Lean.Json.getStr?
    let want ← pair.getArrVal? 1 >>= Lean.Json.getBool?
    if seen.contains input || input.utf8ByteSize > 96 then throw "duplicated or oversized probe"
    seen := seen.push input
    if let some (prog,entry) := compiled then
      work := work + (input.utf8ByteSize + 1) * prog.size
      if Cel.Regex.search prog entry input != want then throw s!"{p.take 60} on {quote input}"
  if work > 2^22 then throw s!"probe work limit exceeded ({work})"

-- Inspect storage and iterator types directly, independently of the
-- compiler's reduction of comprehensions over empty literals.
private def collections : Except String Unit := do
  -- Both uses pass on an empty carrier in isolation. After specialization
  -- the checker must reject the conflict, independent of visitation order.
  for (start,left,right,stop) in [
      ("[[]].all(xs, xs.all(v, ", "v < this", "'x' in xs", "))"),
      ("[[]].all(xs, xs.all(v, ", "v < this", "xs.contains('x')", "))"),
      ("[{}].all(m, m.all(k, ", "k == 1", "'x' in m", "))"),
      ("[{}].all(m, m.all(k, ", "k == 1", "m['x'] == 1", "))"),
      ("[[]].all(xs, ", "[xs, [this]].size() == 2", "[xs, ['x']].size() == 2", ")"),
      ("[[]].all(xs, ", "{'x': xs, 'y': [this]}.size() == 2", "{'x': xs, 'y': ['x']}.size() == 2", ")"),
      ("[[]].all(xs, ", "(xs + [this]).size() == 1", "(xs + ['x']).size() == 1", ")"),
      ("[[]].all(xs, ", "(true ? xs : [this]).size() == 0", "(true ? xs : ['x']).size() == 0", ")")] do
    for (a,b) in [(left,right),(right,left)] do
      let src := start ++ a ++ " && " ++ b ++ stop
      if (compile {root := .i64} src).isOk then throw s!"accepted conflicting uses in {src}"
  -- Inspect the actual slots even when the inner loop visits no values.
  for source in ["[[]]", "[[].filter(i, i == [1])]", "[[].filter(i, i == {'k': 1})]"] do
    let tree ← compile {} (source ++ ".all(xs, [[]].all(ys, xs.all(a, ys.all(b, a < b))))")
    let [outer,body] := tree.args | throw "missing linked comparison"
    let inner :: _ := body.args | throw "missing second iterator"
    unless outer.ty.element.element == .i64 && inner.ty == outer.ty do
      throw s!"unexpected ordered carriers {outer.ty}, {inner.ty}"
  -- A hole may occur on either side of an order. Once the live equality
  -- fills it, incompatible scalars and unordered collections must fail.
  for cmp in ["this < v", "v > this", "this >= v", "v <= this"] do
    for (other,reason) in [("'x'", "incomparable"), ("[]", "unordered type")] do
      let src := s!"[[]].all(xs, xs.all(v, v == {other} && {cmp}))"
      let .error why := compile {root := .i64} src | throw s!"accepted {src}"
      unless why.startsWith reason do throw why
  for src in ["{}.all(k, [k] == [null])", "{}.filter(k, [null] != [k])",
              "[].filter(k, {'x': [k]} == {'x': [null]})"] do
    let tree ← compile {} src
    let recv :: _ := tree.args | throw "missing empty receiver"
    unless recv.ty.iterator.key do throw s!"invalid inferred storage in {src}"
  for src in ["{null: 1}", "{}[null]", "[null] == [true]", "[1] == [null]"] do
    if (compile {} src).isOk then throw s!"accepted invalid null operand in {src}"
  -- An empty receiver has no evidence for the key of a nonempty map.
  -- The sibling and the consumer below each supply such evidence.
  for key in ["[][0]", "{}[0]", "dyn([][0])", "dyn(dyn({}[0]))"] do
    let literal := "{" ++ key ++ ": 1}"
    if (compile {} (literal ++ ".size() == 1")).isOk then throw s!"invented key type for {key}"
    discard <| compile {} ("{" ++ key ++ ": 1, 'x': 2}")
    discard <| compile {} (literal ++ "[1] == 1")
  -- Ordering constrains the domain but does not specify one. Check the
  -- original slots even after several iterators share their requirements.
  let loop := fun body => "[[]].all(xs, xs.all(k, " ++ body ++ "))"
  for op in ["<", "<=", ">", ">=", "==", "!="] do
    let rel := "k " ++ op ++ " k"
    for key in ["k", "dyn(k)", "true ? k : k", "k + k"] do
      let use := "{" ++ key ++ ": 1}.size() == 1"
      for body in [rel ++ " && " ++ use, use ++ " && " ++ rel] do
        if (compile {} (loop body)).isOk then throw s!"invented map key in {body}"
    discard <| compile {} (loop (rel ++ " && {k: 1}[1] == 1"))
    discard <| compile {} (loop ("{k: 1, 'x': 2}.size() == 2 && " ++ rel))
  let linked := loop "xs.all(j, k < j && {j: 1}.size() == 1)"
  if (compile {} linked).isOk then throw "invented key type for linked ordered slots"
  let left := "[].filter(i, i == this)"
  let right := "[].filter(j, j == dyn(1u))"
  for (a,b) in [(left,right),(right,left)] do
    for text in [s!"[{a}, {b}]", "{'a': " ++ a ++ ", 'b': " ++ b ++ "}", s!"true ? {a} : {b}"] do
      let tree ← compile {root := .i64} text
      let results := tree.args.filter (·.ty matches .seq ..)
      let some first := results.head? | throw "missing comprehension"
      unless results.length == 2 && first.ty.element.integral &&
          results.all (fun x => x.ty == first.ty && x.args.head?.any (·.ty == first.ty)) do
        throw s!"inconsistent sibling carriers in {text}"
  for ty in [Ty.f32, Ty.f64] do
    for op in ["all", "exists", "exists_one", "existsOne", "filter", "map"] do
      let tree ← compile {root := ty} ("{}." ++ op ++ "(k, k == dyn(this))")
      let [recv,body] := tree.args | throw "missing traversal"
      unless recv.ty.iterator == .i64 && body.args.head?.any (·.ty == .i64) &&
          body.args.getLast?.any (·.ty == ty) do throw s!"wrong key or comparison width in {op}"
    for text in ["this in {}", "dyn(this) in {}", "{}[dyn(this)]", "this in (true ? {} : {})"] do
      let tree ← compile {root := ty} text
      unless tree.args.any (·.ty.iterator == .i64) do throw s!"invalid storage key in {text}"
    if (compile {root := ty} "{this: true}").isOk then throw "literal floating key accepted"
    if (compile {root := ty} "[[]].filter(i, i == [this] && i == ['x'])").isOk then
      throw "incompatible types for a visited element"
  for text in ["{'k': 1}.map(k, k)", "{'k': 1}.filter(k, true)", "{'k': 1}.exists_one(k, true)",
      "[].filter(i, startsWith(i, 'x'))", "{}.all(k, contains(k, 'x'))"] do
    if (compile {} text).isOk then throw s!"unsupported operation accepted in {text}"

private def whitespace : Except String Unit := do
  let trim := Protovalidate.Codegen.trimSpace
  let spaces := List.range' 0x09 5 ++ [0x20, 0x85, 0xa0, 0x1680] ++
    List.range' 0x2000 11 ++ [0x2028, 0x2029, 0x202f, 0x205f, 0x3000]
  for cp in spaces do
    let ch := String.singleton (Char.ofNat cp)
    let inner := "a" ++ ch ++ "b"
    unless (trim ch).isEmpty && trim (ch ++ inner ++ ch) == inner do
      throw s!"incorrect whitespace trimming at {cp}"
  for cp in [0x1c, 0x180e, 0x200b, 0xfeff] do
    let ch := String.singleton (Char.ofNat cp)
    unless trim (" " ++ ch ++ "\t") == ch do throw s!"non-whitespace trimmed at {cp}"

-- Inspect the solved types before printing. A non-null result alone
-- would not distinguish a map's scalar key from its message value.
private def sparseHints : Except String Unit := do
  for t in [Ty.i32,.u32,.f32] do
    let ctx : Context := {root := .sparse t, batch := true}
    let tree ← compile ctx "this.filter(i, true).map(v, v + v)"
    let [xs,sum] := tree.args | throw "missing map operands"
    unless xs.ty == .seq t && sum.args.all (·.ty == t) && sum.ty == t.wide &&
        tree.ty == .seq t.wide do throw s!"lost {t} storage or promotion"
  -- The indexed value stays narrow even when the iterator is a key
  -- whose arithmetic has a different signedness.
  for (valTy,key,expr) in [
      (Ty.i32,Ty.u64,"k + k == 2u"), (.i32,.u64,"2u == k + k"),
      (.i32,.u64,"k + k < 5u"), (.i32,.u64,"k == 4294967295u"),
      (.u32,.i64,"k + k == -2"), (.u32,.i64,"k == -1"),
      (.string,.u64,"k + 1u == 2u && this[k] == 'ok'"),
      (.bool,.u64,"this[dyn(k)] && k == 1u"),
      (.string,.u64,"k != -1 && k + 1u == 2u"), (.string,.u64,"k + 1u == 2u && k != -1"),
      (.bool,.i64,"k == 1.0"), (.string,.i64,"1.0 == k"),
      (.i32,.i32,"k == 1u && k + 1 == 2"), (.i32,.i32,"k + 1 == 2 && k == 1u")] do
    let tree ← compile {root := .sparse valTy, batch := true} s!"this.all(k, {expr})"
    let [xs,_] := tree.args | throw "missing iteration"
    unless xs.ty.element == valTy && xs.ty.iterator == key do
      throw s!"confused {key} key and {valTy} value in {expr}"
  for t in [Ty.i32,.u32,.enum "Tier"] do
    let ctx : Context := {root := .sparse t, batch := true}
    let tree ← compile ctx "this.all(k, k == 4294967296 && this[k] == 1)"
    let [_,pred] := tree.args | throw "missing iteration"
    let [key,value] := pred.args | throw "missing comparisons"
    unless key.args.head?.any (!·.direct) && value.args.head?.any (fun a => a.direct && a.ty == t) do
      throw s!"wrong direct domain for {t}"
    if let .ok _ := compile ctx "this.all(k, this[k] == 4294967296)" then
      throw s!"lost indexed {t} range"
  let line := Ty.path ".by_name[*]"
  let ctx : Context := {
    root := .msg "Cart", batch := true
    field := fun _ key =>
      pure {name := key, ty := if key == "by_name" then .sparse line key else .sparse .i32 key}}
  let loop := "this.by_name.all(k, k != null)"
  for use in ["has(dyn(this.by_name).k)", "'k' in this.by_name", "this.by_name['k'] != null",
              "this.by_name.exists(k, k == 'k')"] do
    for first in [true,false] do
      let tree ← compile ctx (if first then loop ++ " && " ++ use else use ++ " && " ++ loop)
      let some quantified := tree.args[if first then 0 else 1]? | throw "missing quantifier"
      let [xs,body] := quantified.args | throw "missing iteration"
      unless xs.ty == .hinted line "" .string && body.args.head?.any (fun k => k.ty == .string && k.sparse) do
        throw s!"lost string key from {use}"
  -- Only a declared key proves an operand's type. Inferring String from
  -- a method signature must preserve the dynamic overload check.
  for t in [Ty.map .string line, .sparse line] do
    let tree ← compile {root := t, batch := true} "this.all(k, k.startsWith('x') != null)"
    let [xs,body] := tree.args | throw "missing string predicate"
    let some k := body.args.head?.bind (·.args.head?) | throw "missing method receiver"
    unless xs.ty.iterator == .string && xs.ty.element == line && k.ty == .string &&
        k.sparse == t.hasHint && xs.ty.hasHint == t.hasHint do throw "lost key declaration status"
  discard <| compile ctx "this.left == this.right"
  for pred in ["v + 1 > 0", "v == 1u"] do
    discard <| compile ctx s!"this.left.all(v, {pred}) && this.left == this.right"
  for t in [Ty.f32,.f64] do
    for call in ["v.isNan()", "v.isInf()", "v.isInf(1)", "v.isFinite()", "(v + v).isFinite()"] do
      for pred in [s!"v == 0u || {call}", s!"{call} || v == 0u"] do
        let tree ← compile {root := .sparse t, batch := true} s!"this.all(v, {pred})"
        unless tree.args.head?.any (·.ty.iterator == t) do
          throw s!"lost floating domain in {pred}"
  -- The empty literal gets the promoted value type. Lean supplies the
  -- actual map key from the opposite operand, even under a list.
  for pred in ["[this] == [{}]", "[{}] != [this]"] do
    let t ← compile {root := .sparse .i32, batch := true} pred
    unless t.args.any (·.ty == .seq (.map .hole .i64)) do
      throw s!"premature empty map specialization in {pred}"
  for k in [Ty.bytes, .f64, .option .i64, .option (.option .string), .msg "Key"] do
    for src in ["this == {}", "{} != this", "dyn(this) == {}", "[this] == [{}]"] do
      discard <| compile {root := .map k .bool, batch := true} src
  -- The index constrains a domain, never a storage width. Reading the
  -- value from the target yields its declared type independently.
  for (target,domain) in [(Ty.map .string .bool, Ty.string), (.map .u32 .bool, .u64),
                          (.map .i64 .bool, .i64), (.seq .bool, .i64)] do
    let pair : Context := {
      root := .msg "Pair", batch := true
      field := fun _ name => pure {name, ty := if name == "fst" then .sparse .bytes name else target}}
    let tree ← compile pair "this.fst.all(k, this.snd[k])"
    let [xs,body] := tree.args | throw "missing indexed expression"
    unless xs.ty.iterator == domain && xs.ty.element == .bytes && body.ty == .bool &&
        !body.sparse && body.args[1]?.any (fun k => k.sparse && k.ty == domain) do
      throw s!"lost key or value evidence for {target}"
  let numeric : Context := {root := .sparse .i32, batch := true}
  for input in ["k", "dyn(k)", "[k][0]", "{'a': k}.a", "true ? k : k"] do
    let t ← compile numeric s!"this.map(k, double({input}))"
    let [_,body] := t.args | throw "missing conversion"
    unless !body.sparse && body.args.head?.any (·.sparse) &&
        (requirements t).contains "FloatingParsing" do
      throw s!"lost conversion guard for {input}"
  for bad in ["[k, 'x', 1]", "[1, 'x', k]", "{k: 1, 'x': 2, 3: 4}",
              "{'a': k, 'b': 1, 'c': 'x'}", "[k, true ? 'x' : 1]"] do
    if (compile numeric s!"this.all(k, ({bad}).size() == 3)").isOk then
      throw s!"incompatible siblings accepted in {bad}"
  -- An open query may miss a typed map. It never changes which keys a
  -- literal may store or what the validator frontend accepts.
  for ty in [Ty.bytes, .f64, .seq .i64, .map .string .i64, .timestamp, .duration, .null, .msg "Pair"] do
    for src in ["this in {'x': 1}", "{'x': 1}[this] == 1"] do
      if (compile {root := ty, batch := true} src).isOk then
        throw s!"accepted incompatible static {ty} probe in {src}"
      let query := src.replace "this" "dyn(this)"
      discard <| compile {root := ty, batch := true} query
      if (compile {root := ty, closed := true} query).isOk then
        throw s!"batch probe admitted in validator: {query}"
    for src in ["{this: 1}", "{dyn(this): 1}"] do
      if (compile {root := ty} src).isOk then throw s!"accepted invalid {ty} key in {src}"
  for (ty,src) in [(Ty.f64,"this.isFinite()"), (.string,"this.trim()"), (.string,"this.lowerAscii()")] do
    discard <| compile {root := ty, batch := true} src
    if (compile {root := ty, closed := true} src).isOk then
      throw s!"batch extension admitted in validator: {src}"

private def binding : Except String Unit := do
  for (ty,bound,over) in [(Ty.u32,"4294967295u","4294967296u"),
      (.i32,"-2147483648","-2147483649"), (.i32,"2147483647","2147483648")] do
    for (l,r) in [("[","]"),("{",": true}"),("dyn([","])"),("dyn({",": true})"),
                  ("dyn(dyn([dyn(",")]))"),("dyn(dyn({dyn(","): true}))")] do
      let member := fun n => "this in " ++ l ++ n ++ r
      discard <| compile {root := ty} (member bound)
      let .error why := compile {root := ty} (member over) | throw s!"accepted {member over}"
      unless why.contains s!"outside {ty} range" do throw why
  discard <| compile {root := .u32} "this in {1u: 4294967296u}"
  discard <| compile {root := .u32} "this + 1u in dyn([4294967296u])"
  for (ty,s) in [(Ty.i32,"(0 + 9223372036854775807) > dyn(this)"),
      (.u32,"(18446744073709551615u - 2u) != this"),
      (.u32,"this in [65536u * 65536u]"),(.i64,"-dyn(-9223372036854775808) == this"),
      (.i64,"this == (9223372036854775806 + 1) + 1")] do
    if (compile {root := ty} s).isOk then throw s!"out-of-range constant accepted: {s}"
  for s in ["this == 2147483646 + 1", "this + 1 == 2147483647 + 1", "this == 1 / 0"] do
    discard <| compile {root := .i32} s
  -- Call style is checked before receiver and argument lists are joined.
  for name in ["startsWith", "endsWith", "contains", "isIp", "isIpPrefix",
               "isHostAndPort", "isEmail", "isHostname", "isUri", "isUriRef",
               "isNan", "isInf", "unique", "all", "exists", "exists_one", "existsOne", "filter", "map"] do
    let args := if ["startsWith","endsWith","contains"].contains name then "this, 'a'"
      else if name == "isHostAndPort" then "this, true"
      else if comprehension name then "this, i, true" else "this"
    let .error why := compile {} s!"{name}({args})" | throw s!"accepted global {name}"
    unless why == s!"{name} requires a receiver" do throw why
  for name in ["int","uint","double","bool","bytes","string","duration","timestamp","dyn","has"] do
    if (compile {} s!"this.{name}()").isOk then throw s!"accepted member {name}"
  for expr in ["this.size()", "size(this)", "this.matches('a')", "matches(this, 'a')"] do
    discard <| compile {root := .string} expr
  let used := freeNames (← parse "this.roles.exists(role, role == wanted) && now == now")
  unless (used.filter (· != "this")).mergeSort == ["now","wanted"] do throw "binder escaped"
  let clock := "now < timestamp('2000-01-01T00:00:00Z')"
  if (compile {} clock).isOk then throw "implicit evaluation clock"
  let withTime ← translate (← compile {clock := true} clock) "x" "time"
  unless withTime.code.yes.startsWith "time < " do throw "explicit clock ignored"
  let tree ← compile {root := .seq .i64} "this.all(b, b <= this[0])"
  let views : Views := [("other", ⟨"«b_1».nums","h.«present»",some "(h_1.getD default)"⟩)]
  let hygiene ← translate tree (subject := some "b.nums") (views := views)
  unless hygiene.code.yes.contains "∀ b_2 ∈" && hygiene.code.yes.contains "if h_2 :" do
    throw s!"captured an injected identifier: {hygiene.code.yes}"
  for word in ["lemma","module","prelude","this","forall","exists","fun","match","with","where",
      "let","have","show","from","by","do","if","then","else","in","for","return","mut",
      "macro","syntax","theorem","def","structure","class","instance","namespace","end","open",
      "import","section","variable","universe","axiom","opaque","abbrev","partial","unsafe",
      "noncomputable","private","protected","scoped","local","attribute","deriving","extends",
      "renaming","hiding",
      "export","set_option","rec","nomatch","nofun","calc","try","catch","finally","unless",
      "while","repeat","break","continue","Type","Sort","Prop","_","decreasing_by","termination_by"] do
    unless ident word == s!"«{word}»" do throw s!"unquoted identifier {word}"
  let m : Ty := .seq (.map .string .i32)
  if (compile {root := m} "this[0]['k'].nonexistent == 0").isOk then throw "scalar field selection"
  for expr in ["this.filter(m, m.key == 0).size() > 0", "this.map(m, m['k']).size() > 0",
               "this.exists_one(m, m.value > 0)"] do
    if ((compile {root := m} expr) >>= (translate ·)).isOk then throw s!"escaped lookup: {expr}"

private def checkGrowth (base op : String) (budget := 200) : Except String Unit := do
  let mut expr := base
  for n in [1:25] do
    expr := op.replace "$" expr
    let t ← translate (← compile {root := .i64} expr)
    for code in [t.code.yes,t.code.no] do
      let copies := (code.splitOn "Cel.divOk").length - 1
      unless code.length ≤ budget * (n+1) && copies == 1 do
        throw s!"{op} generated {copies} guards and {code.length} characters at depth {n}"

private def limits : Except String Unit := do
  let times (n : Nat) (s : String) := String.join (List.replicate n s)
  for (before,after) in [("(", " ? true : false)"), ("(", " ? this != 3 : this == -1)"),
      ("((true ? ", " : false) ? true : false)"), ("((", " && true) ? true : false)"),
      ("((", " == true) ? true : false)")] do
    let mut expr := "(10 / this > 0 ? true : false)"
    for n in [1:25] do
      expr := before ++ expr ++ after
      let t ← translate (← compile {root := .i64} expr)
      for code in [t.code.yes,t.code.no] do
        unless code.length ≤ 320 * (n+1) && (code.splitOn "Cel.divOk").length == 2 do
          throw s!"nested condition duplicated the guard or grew to {code.length} at {n}"
  -- Start from an ordinary guarded comparison, before any subexpression
  -- has acquired a shared outcome. Each operator must keep it shared.
  for op in ["[true].all(i, $)", "[true].exists(i, $)", "[true].exists_one(i, $)",
             "[true].existsOne(i, $)", "!($)", "($ && true)", "($ || false)",
             "(($) == true)", "(($) != false)"] do
    checkGrowth "10 / this > 0" ("(" ++ op ++ " ? true : false)")
  -- List elements are evaluated before a quantifier can absorb errors.
  for op in ["![$].all(i, i)", "![$].exists(i, i)", "![$].exists_one(i, i)", "![$].contains(true)"] do
    checkGrowth "!(10 / this > 0)" op
  -- A strict traversal must keep the computation shared through every
  -- consumer, including non-Boolean intermediates and a filtered map.
  for op in ["[true].map(i, ($) ? true : false).all(j, j)",
             "[true].filter(i, ($) ? true : false).all(j, j)",
             "[true].filter(i, ($) ? true : false).exists(j, j)",
             "[true].map(i, ($) ? true : false).exists_one(j, j)",
             "[true].map(i, ($) ? true : false)[0]",
             "[true].filter(i, ($) ? true : false).size() > 0",
             "true in [true].map(i, ($) ? true : false)",
             "[true].map(i, ($) ? true : false) == [true]",
             "[true].map(i, ($) ? true : false).contains(true)",
             "[true].map(i, ($) ? true : false, !i).exists(j, !j)",
             "[true].map(i, !($)).size() > 0", "[true].filter(i, !($)).exists(j, j)",
             "[!($)].size() > 0", "true in [!($)]"] do
    checkGrowth "10 / this > 0" op 360
  for op in ["([true].map(i, ($) ? true : false) + [false]).exists(j, j)",
             "(true ? [true].map(i, ($) ? true : false) : [false]).all(j, j)",
             "[[true].map(i, ($) ? true : false)].all(j, j[0])",
             "[true].map(i, i, ($) ? true : false).filter(j, j).size() > 0"] do
    checkGrowth "10 / this > 0" op 500
  let .call "!_" none [.literal (.signed (-1))] ← parse "!- 01" | throw "signed primary"
  if (parse "!-this").isOk || (parse "!-1u").isOk then throw "invalid chained prefix"
  for n in [249,250,251] do
    for (s,allowed) in [(times n "(" ++ "x" ++ times n ")",decide (n < 250)),
        (times n "f(" ++ "x" ++ times n ")",decide (n < 250)),
        ("x" ++ times n ".x",decide (n ≤ 250)),("x" ++ times n "+1",decide (n ≤ 250)),
        ("x" ++ times n "&&true",true)] do
      unless (parse s).isOk == allowed do throw s!"depth error {s.take 20} ({n})"
  unless (parse (times 99999 " " ++ "x")).isOk && !(parse (times 100000 " " ++ "x")).isOk do
    throw "wrong CEL input size limit"
  let dots := "(?:(?:" ++ times 3355 "." ++ "){500}){2}"
  for (s,cost) in [("",1),("^é.$",4),("()",3),("(?:ab|cd)",5),("a|b",3),
      ("a*",3),("a+",2),("a?",2),("a{0}",1),("a{0,}",3),("(?:ab){3,}",7),("(?:ab){2,5}",13),
      ("(a){2}",6),(dots ++ "a{443}",3355443),(dots ++ "a{444}",3355444),
      ("(?:" ++ dots ++ "a{443}){0}",1),("(?:" ++ dots ++ "a{444}){0}",3355444)] do
    let (a,_) ← Cel.Regex.Parser.parseAlt s.toList
    let n := (Cel.Regex.Parser.shape a).size
    unless n == cost do throw s!"instruction charge {s.take 24}: {n}, expected {cost}"
  for (s,cost) in [("^.$",0),("éx",6),("((éx))",6),("(?:(?:éx))",18),
      ("(?:ab|cd)",8),("a|c|e",12),("(?:a|c|e)",30),("[a-cb-df]",12),("\\W",30),
      ("[\\x{D7FF}-\\x{E000}]",6),("[\\x{D7FF}\\x{E000}]",12),
      ("[^\\x00-\\x{D7FF}\\x{E000}-\\x{10FFFF}]",6),
      ("[a-z]{512}",2),("(?:ab){0}",8),("(?:ab){512}",8),
      (times 1000 "(?:" ++ times 11200 "a" ++ times 1000 ")",33633600)] do
    let (a,_) ← Cel.Regex.Parser.parseAlt s.toList
    let n := (Cel.Regex.Parser.patternShape s.toList 1 false a).closeRunes a
    unless n == cost do throw s!"rune charge {s.take 24}: {n}, expected {cost}"
  for body in ["a|b|(?:a|b|zz)","(?:zz|a|b)|a|b","[ab]|(?:(?:a|b)|zz)","a|b|(?:a|b|(?:a|b|zz))"] do
    if Cel.Regex.accepts (times 998 "(" ++ body ++ times 998 ")") then
      throw s!"factored height underestimated for {body}"
  let stale := "h(" ++ times 13 ".{512}" ++ ")"
  for s in ["(?:" ++ times 3 (stale ++ "|") ++ stale ++ ")(?:ab|ac){512}",
      "(?:x{512}x{512}x{512}){0}a(?:" ++ times 6554 "q" ++ ")[a]{512}",
      "(?:(?:" ++ times 1678 "a|" ++ "a){500}){2}"] do
    if Cel.Regex.accepts s then throw s!"size bound underestimated for {s.take 20}"

def main (args : List String) : IO Unit := do
  let dir := args.headD "Test/Parity"
  cases (dir ++ "/parse.jsonl") 1049 parserCase
  cases (dir ++ "/regex.jsonl") 104 regexCase
  cases (dir ++ "/types.jsonl") 662 typesCase
  cases (dir ++ "/probes.jsonl") 48 probes
  if let .error why := whitespace then throw (IO.userError why)
  if let .error why := collections then throw (IO.userError why)
  if let .error why := sparseHints then throw (IO.userError why)
  if let .error why := binding then throw (IO.userError why)
  if let .error why := limits then throw (IO.userError why)
