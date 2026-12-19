module

public import Protovalidate.Codegen.Term
import Protovalidate.Cel
import Protobuf.Codegen.Model
import Lean.Data.Name

namespace Protovalidate.Codegen.CEL
open Cel.Source

public structure Translation where
  binder : String
  code : Term
  warnings : List String

/-- Logical subexpressions use True/False. At the standalone boundary a
Boolean literal is a value, including when wrapped in dyn. -/
private def Translation.boolLiteral (t : Translation) : Option Bool :=
  if t.code.literal && t.code.ty == .bool then some (t.code.text == "True") else none

public def Translation.form (t : Translation) : Form :=
  if t.boolLiteral.isSome then .bool else if t.code.guards.isEmpty then t.code.sort else .prop

public def Translation.lean (t : Translation) :=
  if let some b := t.boolLiteral then toString b
  else if t.code.literal && t.code.ty == Ty.null then "none"
  else t.code.yes

/-- Make the Bool coercion explicit in a validator. Otherwise unifying a
decision with its projection can unfold the whole test (including floats). -/
public def Translation.predicate (t : Translation) :=
  if let some b := t.boolLiteral then s!"{b} = true"
  else if t.form == Form.bool then t.code.paren 51 ++ " = true"
  else t.code.yes

public def Translation.prec (t : Translation) :=
  if t.code.guards.isEmpty then t.code.prec else 1024

private abbrev PrintM := StateT (List String) (Except String)

private def alloc (base : String) : PrintM String := do
  let name := fresh (← get) base
  modify (name :: ·)
  return ident name

private def guardFor (condition : String) (kind := GuardKind.check) : PrintM Guard := do
  return {name := ← alloc "h",test := condition,kind}

private def lookup (opt : String) (t : Ty) (gs : List Guard) : PrintM Term := do
  let bind := opt.length > 36
  let v ← if bind then alloc "lookup" else pure opt
  let g ← guardFor (v ++ ".isSome")
  let guard := {g with binding := if bind then some (v,opt) else none, kind := .lookup}
  return Term.value s!"{v}.get {g.name}" t (gs ++ [guard]) 1022

private def shared (p : Term) :=
  p.outcome.isSome || p.guards.any (fun g => g.kind == .shared || g.kind == .bind)

private def asValue (a : Term) : PrintM Term := do
  if a.sort != .prop then return a
  if shared a then
    let v ← alloc "result"
    let g ← guardFor (v ++ ".isSome")
    return Term.value s!"({v}.getD false)" .bool [{g with binding := some (v,a.asOption), kind := .shared}]
  -- Preserve the direct definedness proposition for a guarded negation.
  -- A surrounding collection or call can then share this value.
  if a.negative.isSome && !a.guards.isEmpty then
    let valid ← guardFor s!"(({a.yes}) ∨ ({a.no}))"
    return Term.value s!"(decide ({a.yes}))" .bool [{valid with kind := .shared}]
  return Term.value (protect a.boolean) .bool a.guards

private def literal (v : Literal) : Term :=
  let s := match v with
    | .boolean b => if b then "True" else "False"
    | .null => Ty.null.label ++ ".null"
    | .signed i => toString i
    | .unsigned n => toString n
    | .double b => floatText b
    | .bytes b => bytesText b
    | .string t => quote t
  { text := s, ty := .literal v, literal := true
    sort := if v matches .boolean _ then .prop else .term
    prec := if s.startsWith "-" then 75 else 1024 }

private def usesOutcome (p : Term) :=
  shared p || (p.negative.isSome && !p.total)

private def logical (andOp : Bool) (a b : Term) : Term :=
  let (op,neg,prec) := if andOp then ("∧","∨",35) else ("∨","∧",30)
  -- CEL associates to the left. Print homogeneous chains in Lean's
  -- right-associated order for direct .1 / .2 projections.
  let lhs := if a.prec == prec && a.guards.isEmpty then a.text else protect a.yes
  let pos := s!"{lhs} {op} ({b.yes})"
  let other := if a.total && b.total then none else some s!"({a.no}) {neg} ({b.no})"
  -- If the result becomes another condition, reference each operand once
  -- while preserving CEL's absorption of errors on either side.
  let outcome := other.map fun _ => s!"(Cel.logical {andOp} ({a.asOption}) ({b.asOption}))"
  { Term.prop pos prec with negative := other, outcome }

-- A successful inequality requires a successful false comparison. The
-- same rule applies when the other operand is null or an empty literal.
private def equalityResult (unequal : Bool) (gs : List Guard) (test : String) : Term :=
  let result := Term.ofOutcome (Guard.close gs (protect test) "none")
  if unequal then result.negated else result

private def comparison (op : String) (dx dy : Bool) (x y : Term) (dynamic := false) : PrintM Term := do
  let (sym,fn) := match op with
    | "_<_" => ("<","less")
    | "_>_" => (">","greater")
    | "_<=_" => ("≤","lessEqual")
    | "_>=_" => ("≥","greaterEqual")
    | "_!=_" => ("≠","equal")
    | _ => ("=","equal")
  let eq := fn == "equal"
  let ne := op == "_!=_"
  let sparse := x.runtime || y.runtime
  -- Keep total propositions readable. Fallible operands must first
  -- produce Boolean values, since an error is distinct from false.
  let proposition := fun (p : Term) => p.sort == .prop && !p.literal
  if eq && !dynamic && !sparse && x.total && y.total && (proposition x || proposition y) then
    let iff := Term.prop s!"{x.paren 21} ↔ {y.paren 21}" 20
    return if ne then iff.negated else iff
  if eq && !sparse && x.ty == .bool && y.ty == .bool && !(x.total && y.total) then
    let value := s!"(Cel.boolEq ({x.asOption}) ({y.asOption}))"
    return Term.ofOutcome (if ne then s!"({value}.map Bool.not)" else value)
  -- Opposite operands supply inference hints, not evidence of the
  -- actual container. A [*] receiver may still be a map against a list.
  let a ← asValue x
  let b ← asValue y
  let gs := a.guards ++ b.guards
  let boolean := fun (s : String) => Term.value (if ne then "!(" ++ s ++ ")" else s) .bool gs 1022
  -- An empty operand has no element to compare. Its elaborated carrier
  -- may only be a provisional hint. Keep both computations' guards.
  if eq && (dynamic || sparse) && (a.empty || b.empty) then
    if a.empty && b.empty then
      return boolean (toString ((a.ty matches .map ..) == (b.ty matches .map ..)))
    let (empty,other) := if a.empty then (a,b) else (b,a)
    return equalityResult ne gs s!"Cel.EmptyMatch.test? {other.paren} {empty.ty matches .map ..}"
  -- Only the operand's actual Lean type can identify an ambiguous key.
  -- An unordered comparison is an error even under logical negation.
  if dynamic || sparse then
    let typed := fun (p : Term) => p.literal || p.isSize || (p.runtime && p.ty == .unknown)
    let arg := fun (p : Term) =>
      if typed p || (!eq && (p.ty matches .enum _)) then p.atWidth else p.paren
    if eq then return equalityResult ne gs (Term.hintedEq a.ty b.ty (arg a) (arg b))
    let test := match op with
      | "_<_" => "== .lt" | "_>_" => "== .gt" | "_<=_" => "!= .gt" | _ => "!= .lt"
    let order := s!"(Cel.ScalarOrder.compare? {arg a} {arg b}).map (· {test})"
    return Term.ofOutcome (Guard.close gs (protect order) "none")
  if a.ty.numeric && b.ty.numeric && a.ty.wide != b.ty.wide then
    let args := a.number ++ " " ++ b.number
    if eq then return boolean ("Cel.Numeric.equal " ++ args)
    let g ← guardFor ("Cel.Numeric.orderOk " ++ args)
    return Term.value s!"Cel.Numeric.{fn} {args}" .bool (gs ++ [g]) 1022
  if a.ty.wide == .f64 || b.ty.wide == .f64 then
    if eq then return boolean s!"Cel.floatEq {a.atWidth} {b.atWidth}"
    let g ← guardFor s!"Cel.floatOrderOk {a.atWidth} {b.atWidth}"
    return Term.prop s!"{a.atWidth} {sym} {b.atWidth}" 50 (gs ++ [g])
  if eq && ([Ty.duration,.timestamp].contains a.ty || [Ty.duration,.timestamp].contains b.ty) then
    return Term.value s!"{a.paren} {if ne then "!=" else "=="} {b.paren}" .bool gs 50
  -- A descriptor-free expression can leave the element type for Lean
  -- to infer from the other operand. Only specialize known collections.
  if eq && (a.ty matches .seq .. | .map ..) && a.ty.resolved && b.ty.resolved then
    if let (.seq l _,.seq r _) := (a.ty,b.ty) then
      if l.wide == r.wide && (l.integral || [Ty.bool,.string,.bytes].contains l) then
        return Term.prop s!"{a.castTo a.ty.promoted} {sym} {b.castTo b.ty.promoted}" 50 gs
    return boolean (Term.equal a.ty b.ty a.paren b.paren)
  let operand (p q : Term) (direct otherDirect : Bool) :=
    if p.isSize then
      if q.isSize || (q.literal && !q.text.startsWith "-") || q.ty == .unknown then p.paren 51
      else p.atWidth
    else if p.literal && p.ty.integral && q.ty.integral then
      if q.isSize && !p.text.startsWith "-" then p.paren 51
      else if otherDirect && q.ty != q.ty.wide then
        let width := if q.ty matches .enum _ then Ty.i32 else q.ty
        s!"({p.text} : {width})"
      else p.atWidth
    else if p.ty.numeric && !p.literal && (!q.literal || !direct) && p.ty != q.ty then p.atWidth
    else if p.ty matches .enum _ then p.paren ++ ".toInt32"
    else p.paren 51
  return Term.prop s!"{operand a b dx dy} {sym} {operand b a dy dx}" 50 gs

-- Bind the selected overload independently of its result. Null tests
-- can discard the value, but never the possibility of a type error.
private def checkedValue (test : String) (t : Ty) (gs : List Guard) : PrintM Term := do
  let v ← alloc "result"
  return Term.value v t (gs ++ [{name := v, test := protect test, kind := .bind}])

-- Keep the success binder separate from any Option in the stored value.
private def storeAs (p : Term) (t : Ty) : PrintM Term :=
  if t.packed then checkedValue (p.pack t) t p.guards
  else pure (Term.value (p.castTo t) t p.guards)

private def argument (p : Term) (t : Ty) (dynamic := false) : PrintM Term := do
  if !dynamic && !p.runtime then return p
  checkedValue s!"Cel.Argument.get? (β := {t}) {p.atWidth}" t p.guards

-- Extract truth only at a predicate boundary. A stored Boolean may be
-- optional or tagged, and a missing value must fail even under negation.
private def asPredicate (batch : Bool) (x : Checked) (p : Term) : PrintM Term := do
  if batch && (x.fromField || x.isDyn || x.lateBound batch || p.runtime) then
    argument (← asValue p) .bool true
  else pure p

private def arithmetic (op : String) (tree : Checked) (a b : Term) : PrintM Term := do
  let ty := if tree.ty matches .seq .. then Term.commonStorage tree.ty [a,b] else tree.ty
  let runtime := tree.sparse || tree.fromField || a.runtime || b.runtime || ty.packed
  let (sym,fn,prec) := match op with
    | "_+_" => ("+","add",65)
    | "_-_" => ("-","sub",65)
    | "_*_" => ("*","mul",70)
    | "_/_" => ("/","div",70)
    | _ => ("%","mod",70)
  -- With a single numeric peer the CEL overload has a fixed width.
  -- A dynamic key must belong to that domain before arithmetic runs.
  let checkedNumeric := !tree.fromField && a.runtime != b.runtime && ty.numeric
  let (a,b) ← if checkedNumeric then do
      pure (← argument a ty, ← argument b ty)
    else pure (a,b)
  let operand (p q : Term) : PrintM Term := do
    if runtime && p.empty && !q.empty && (p.ty matches .seq ..) then
      return Term.value "(#[] : Array _root_.Empty)" ty p.guards
    else if runtime && (p.ty matches .seq .. | .hinted ..) then
      storeAs p (if ty.packed then ty else p.ty.promoted)
    else if ty matches .seq .. then
      storeAs {p with ty := p.ty.asSequence q.ty} ty
    else return Term.value (p.atWidth (runtime || q.ty != .unknown)) p.ty p.guards
  let lhs ← operand a b
  let rhs ← operand b a
  let (l,r) := (lhs.text,rhs.text)
  let mut gs := lhs.guards ++ rhs.guards
  -- Empty lists are identities only within the list overload. A null
  -- test can discard the result but must still run the dispatch.
  if runtime && !checkedNumeric then
    if let ("_+_", [x,y]) := (op,tree.args) then
      if !ty.packed && y.fromField && !ty.resolved false && needsPeer x then
        return ← checkedValue s!"Cel.Arithmetic.appendLiteral? true {r} {l}" ty gs
      if !ty.packed && x.fromField && !ty.resolved false && needsPeer y then
        return ← checkedValue s!"Cel.Arithmetic.appendLiteral? false {l} {r}" ty gs
    -- The scalar overload on packed operands returns a tagged result.
    -- A later comparison or literal must not treat it as a native number.
    let result := if ty.scalar && (a.ty.packed || b.ty.packed) then Ty.tagged else ty
    return ← checkedValue s!"Cel.Arithmetic.eval? (op := .{fn}) {l} {r}" result gs
  -- HAdd permits unrelated operand types. Use the homogeneous operation
  -- when an empty array needs to infer an opaque element from its sibling.
  if (ty matches .seq ..) && !ty.resolved false then
    return Term.value s!"Array.append {l} {r}" ty gs 1022
  let known := (a.literal && b.literal && (prec == 65 || sym == "*")) ||
               ty == .string || ty == .bytes || (ty matches .seq ..)
  unless known do gs := gs ++ [← guardFor s!"Cel.{fn}Ok {l} {r}"]
  return Term.value s!"{l} {sym} {r}" ty gs prec
where
  needsPeer : Checked → Bool
    | .node (.call "dyn" ..) _ [x] .. => needsPeer x
    | .node (.list (_::_)) _ xs .. => (xs.map fun x => x.empty || needsPeer x).all id
    | _ => false

private def mapLookup (receiver : String) (key : Ty) (index : Term) : String := Id.run do
  if index.ty.wide == .f64 && key.integral then
    return s!"(Cel.lookupDouble{key}? {receiver} {index.atWidth})"
  let get := fun (i : String) =>
    if key == .i32 || key == .u32 then s!"(Cel.lookup{key}? {receiver} {i})"
    else s!"({receiver}[{i}]?)"
  if key.integral && index.ty.integral && key.wide != index.ty.wide then
    let cast := if key.wide == .i64 then "toInt" else "toUInt"
    let i := index.atWidth
    return s!"(if Cel.{cast}Ok {i} then {get s!"(Cel.{cast} {i})"} else none)"
  return get index.atWidth

private def mixedKey (xs i : Term) : Bool :=
  let k := xs.ty.iterator
  (xs.ty matches .map ..) && k.key && (i.ty.key || i.ty.numeric) && k.wide != i.ty.wide

-- The source checker knows the CEL domain. Only the lowered container
-- knows which representation its elements and keys have acquired.
private def elementStorage (actual domain : Ty) : Ty :=
  if actual == .unknown then domain else actual

private def index (x i : Term) (ty : Ty) (direct dynamic : Bool) : PrintM Term := do
  let ty := elementStorage x.ty.element ty
  -- Even a fully typed receiver can be indexed by an iterator from a
  -- different collection. Use the actual operands for checked conversion.
  let disjoint := mixedKey x i && !(x.ty.iterator.integral && i.ty.numeric)
  let query := if dynamic || ty.runtime || x.runtime || i.runtime || disjoint then
    let receiver := if x.literal || x.isSize then x.atWidth else x.paren
    let idx := if i.runtime then i.paren else i.atWidth
    -- Under ¬, Lean can otherwise infer Prop before resolving the lookup.
    let result := if ty == .bool && !x.runtime then " (α := Bool)" else ""
    s!"(Cel.HintedLookup.get?{result} {receiver} {idx})"
  else match x.ty with
    | .map k _ => mapLookup x.paren k i
    | .seq .. =>
      if i.isSize then s!"({x.paren}[{i.text}]?)"
      else if direct && i.literal && i.ty == .i64 && !i.text.startsWith "-" then
        s!"({x.paren}[({i.text} : Nat)]?)"
      else if i.ty.wide == .i64 then s!"({x.paren}[{i.atWidth}]?)"
      else s!"(Cel.Numeric.lookup? {x.paren} {i.number})"
    | _ => s!"({x.paren}[{if i.ty == .u64 then i.atWidth else i.text}]?)"
  let result ← lookup query ty (x.guards ++ i.guards)
  return {result with deferred := x.runtime}

-- Project enum leaves while their value type is still known. An outer
-- map keeps its original keys, even for an array of enums as its value.
private def iterationSource (xs : Term) (projectSequence := false) : Term :=
  if (xs.ty matches .hinted ..) || (projectSequence && (xs.ty matches .seq ..)) then
    {xs with text := xs.projectEnums true, ty := xs.ty.enumView, prec := 1024}
  else xs

-- The needle is a value, even when it is an entire list or map. Project
-- its enum leaves just as for equality, independently of the receiver.
private def searchValue (p : Term) : String :=
  if p.literal || p.isSize || (p.ty matches .enum _) then p.atWidth else p.projectEnums false

private def membership (a y : Term) (batch : Bool) (dynamic := false) : PrintM Term := do
  let dynamic := dynamic || (a.ty.numeric && (y.ty matches .seq .unknown _))
  let y := iterationSource y (projectSequence := dynamic || a.runtime)
  let gs := a.guards ++ y.guards
  let item := if a.literal || a.isSize then a.atWidth else a.paren
  let checkItem := a.runtime || (batch && a.ty.needsBatchEq)
  -- Map lookup observes a successfully evaluated probe. Check its tag
  -- before a missing key (even in an empty map) can produce false.
  let gs ← if batch && checkItem && !(y.ty matches .seq ..) then
      pure (gs ++ [← guardFor s!"Cel.KeyProbe.valid {item}"])
    else pure gs
  if y.ty.iterator == .hole || (y.empty && checkItem) then
    -- An empty sequence still evaluates the needle as a whole value.
    -- An empty map only probes for a key, which always misses.
    if batch && (y.ty matches .seq ..) then
      let miss := s!"(if Cel.MapKeys.valid {item} then some false else none)"
      return Term.ofOutcome (Guard.close gs miss "none")
    return Term.prop "False" 1024 gs
  -- An empty literal has no stored keys to convert and reduces directly
  -- in the source certificate, even for a floating-point search.
  if a.runtime || y.runtime || dynamic || (!y.empty && mixedKey y a) ||
      (a.ty == .null && !y.empty && (y.ty matches .map ..)) then
    let receiver := if y.literal || y.isSize then y.atWidth else y.paren
    return Term.ofOutcome (Guard.close gs s!"(Cel.InMembership.search? {receiver} {searchValue a})" "none")
  let elem := y.ty.memberType a.ty
  let eq := Term.equalFn (a.ty.compared elem) elem
  return Term.value s!"Cel.containsBy {eq} {item} (Cel.toList {y.paren})" .bool gs 1022

private def computedList (t : Ty) (items : String) : PrintM Term := do
  let result ← alloc "items"
  let guard := {name := result, test := items, kind := .bind : Guard}
  return {Term.value (result ++ ".toArray") t [guard] with sequence := some items}

private def chooseResult (c : Term) (yes no : String) : PrintM String := do
  if c.total then return s!"(if {c.text} then {yes} else {no})"
  let v ← alloc "test"
  return s!"({c.asOption}.bind (fun {v} => if {v} then {yes} else {no}))"

private def Term.storage (p : Term) := p.receiver.getD s!"(some {p.paren})"

private def Term.message (p : Term) : Term :=
  {p with text := "(" ++ p.paren ++ ".getD {})", receiver := some p.paren, prec := 1024}

private def conditional (t : Ty) (c a b : Term) : PrintM Term := do
  if t == .bool then
    if c.total && a.total && b.total then
      if b.literal && b.text == "True" then return Term.prop s!"({c.text}) → ({a.text})" 25
      if b.literal && b.text == "False" then return logical true c a
      if a.literal && a.text == "True" then return logical false c b
      let branches := s!"(if {c.text} then {a.text} else {b.text})"
      if a.sort == .bool && b.sort == .bool then return Term.value branches .bool
      return Term.prop branches 1024
    -- Keep the original proposition for a single conditional. Its parent
    -- can bind the result once instead of expanding both outcomes again.
    let e ← chooseResult c a.asOption b.asOption
    -- Keep multiple dependent lookup witnesses in one computation.
    let lookups := (c.guards ++ a.guards ++ b.guards).countP (·.kind == .lookup)
    if lookups > 1 || usesOutcome c || usesOutcome a || usesOutcome b then
      return Term.ofOutcome e
    let choose := fun (yes no : String) => s!"(({c.yes}) ∧ ({yes})) ∨ (({c.no}) ∧ ({no}))"
    return { Term.prop (choose a.yes b.yes) 30 with
             negative := some (choose a.no b.no), outcome := some e }
  if t.packed then
    -- Only the selected branch can fail to pack.
    let arm := fun (p : Term) => Guard.close p.guards (p.pack t) "none"
    return ← checkedValue (← chooseResult c (arm a) (arm b)) t []
  -- A [*] iterator may be a scalar key even when its indexed value is a
  -- list. Preserve the actual arm carrier in the shared Option.
  if (t matches .seq ..) && !a.runtime && !b.runtime && (shared c || shared a || shared b) then
    let arm := fun (p : Term) => Guard.close p.guards s!"some (Cel.toList {p.castTo t})" "none"
    return ← computedList t (← chooseResult c (arm a) (arm b))
  let cond ← asValue c
  let test := if !usesOutcome c && c.sort == .prop then c.text else cond.text
  let message := (t matches .msg ..) && (a.receiver.isSome || b.receiver.isSome)
  let branch := fun (p : Term) => if message then p.storage else p.castTo t
  let result ← if a.guards.isEmpty && b.guards.isEmpty then
      pure (Term.value s!"(if {test} then {branch a} else {branch b})" t cond.guards)
    else
      let arm := fun (p : Term) => Guard.close p.guards s!"some {branch p}" "none"
      lookup s!"(if {test} then {arm a} else {arm b})" t cond.guards
  if !message then return result
  -- Select the optional storage before applying the protobuf default.
  return result.message

-- A native map key alone does not establish that all nested values are
-- valid. Batch observers must also check maps stored inside records.
private def checkedMap (t : Ty) := (t matches .map ..) && t.needsBatchEq

private def builtin (batch : Bool) (op : String) (t : Ty) (source : Expr) (ps : List Term) : PrintM Term := do
  let a::args := ps | throw s!"missing argument to {op}"
  let dynamic := a.runtime || (batch && (source matches .call "dyn" ..))
  if (a.runtime || (batch && !(source matches .literal (.string _)))) &&
      ["int","uint","double","string","bool","bytes","timestamp","duration"].contains op then
    return ← checkedValue s!"Cel.Conversion.convert? (β := {t}) {a.atWidth}" t a.guards
  let a ← match op with
    | "isNan" | "isInf" | "isFinite" => argument a .f64 dynamic
    | "isEmail" | "isHostname" | "isUri" | "isUriRef" | "isIp" | "isIpPrefix" | "isHostAndPort"
    | "trim" | "lowerAscii" | "matches" => argument a .string dynamic
    | _ => pure a
  let args ← match op,args with
    | "isHostAndPort", [b] => pure [← argument b .bool]
    | "isInf", [v] | "isIp", [v] => pure [← argument v .i64]
    | "isIpPrefix", [v,b] => pure [← argument v .i64, ← argument b .bool]
    | _,_ => pure args
  -- Protobuf float receivers have CEL double semantics, also when the
  -- receiver is the field itself, a binder, or an indexed element.
  let x := if a.ty == .f32 && !a.runtime then a.atWidth else a.paren
  let gs := (a :: args).flatMap (·.guards)
  let call := fun (s : String) => Term.value s t gs 1022
  let checked := fun (fn : String) (arg : String) => do
    let g ← guardFor s!"Cel.{fn}Ok {arg}"
    return Term.value s!"Cel.{fn} {arg}" t (gs ++ [g]) 1022
  let version := fun (p : Term) => if p.literal then p.paren else p.atWidth ++ ".toInt"
  match op,args with
  | "-_", [] =>
    if dynamic then
      return ← checkedValue ("Cel.Negation.neg? " ++ a.atWidth) (if a.ty.packed then a.ty else t) gs
    let g ← guardFor ("Cel.negOk " ++ a.atWidth)
    return Term.value ("-" ++ a.atWidth) t (gs ++ [g]) 75
  | "size", [] =>
    if dynamic || (batch && checkedMap a.ty) then return ← checkedValue s!"Cel.size? {x}" .i64 gs
    let size := x ++ ".size"
    let g ← guardFor (size ++ " < 9223372036854775808")
    if gs.any (·.kind == .bind) then return Term.value s!"(Int64.ofNat {size})" .i64 (gs ++ [g])
    return {Term.value size .i64 (gs ++ [g]) with isSize := true}
  | "int", [] => checked "toInt" a.atWidth
  | "uint", [] => checked "toUInt" a.atWidth
  | "bool", [] => checked "toBool" x
  | "string", [] => checked "toString" a.atWidth
  | "double", [] =>
    if let .literal (.string text) := source then
      if let some bits := Cel.Decimal.parseBits? text then return Term.value (floatText bits) .f64
    if a.ty.numeric then return call ("Cel.toDouble " ++ a.atWidth)
    checked "toDouble" a.atWidth
  | "bytes", [] =>
    if a.ty == .bytes then return a
    return Term.value (x ++ ".toUTF8") t gs
  | "timestamp", [] | "duration", [] =>
    if a.ty == t then return a
    if let .literal (.string text) := source then
      let (sec,ns) := if op == "timestamp" then
        ((Cel.timestamp text).seconds.toInt,(Cel.timestamp text).nanos.toInt)
      else ((Cel.duration text).seconds.toInt,(Cel.duration text).nanos.toInt)
      return Term.value s!"({t}.mk ({sec}) ({ns}))" t
    checked op x
  | "contains", [b] =>
    if dynamic || b.runtime then
      let receiver := iterationSource a (projectSequence := true)
      return Term.ofOutcome (Guard.close gs s!"(Cel.ContainsReceiver.contains? {receiver.paren} {searchValue b})" "none")
    return call s!"Cel.contains {x} {b.paren}"
  | "startsWith", [b] | "endsWith", [b] =>
    if dynamic || b.runtime then
      return ← checkedValue s!"Cel.ContainsReceiver.affix? {op == "startsWith"} {x} {b.paren}" .bool gs
    return call s!"{x}.{op} {b.paren}"
  | "matches", [b] => return call s!"Cel.regexMatch {x} {b.paren}"
  | "unique", [] =>
    if dynamic || (batch && a.ty.needsBatchEq) then
      let receiver := iterationSource a (projectSequence := true)
      return ← checkedValue s!"Cel.Distinct.unique? {receiver.paren}" .bool gs
    let el := a.ty.element
    return Term.prop s!"Cel.uniqueBy {Term.equalFn el el} (Cel.toList {x})" 1022 gs
  | "isNan", [] => return call (x ++ ".isNaN")
  | "isFinite", [] => return call (x ++ ".isFinite")
  | "trim", [] => return call ("Cel.trimSpace " ++ x)
  | "lowerAscii", [] => return call (x ++ ".toLower")
  | "isInf", [s] => return call s!"{x}.isInfSign {version s}"
  | "isIp", [v] => return call s!"{x}.isIp {version v}"
  | "isIpPrefix", [b] =>
    if b.runtime then return ← checkedValue s!"Cel.prefix? {x} {b.atWidth}" .bool gs
    if b.ty == .bool then return call s!"{x}.isIpPrefix 0 {b.paren}"
    return call s!"{x}.isIpPrefix {version b}"
  | "isIpPrefix", [v,b] => return call s!"{x}.isIpPrefix {version v} {b.paren}"
  | "isHostAndPort", [b] => return call s!"{x}.isHostAndPort {b.paren}"
  | "isInf", [] | "isIp", [] | "isIpPrefix", [] | "isUri", [] | "isUriRef", []
  | "isEmail", [] | "isHostname", [] => return call (x ++ "." ++ op)
  | _,_ => throw s!"unsupported call {op}"

/-- Consume a strict list inside its own success branch. A failed receiver
aborts before any quantifier can absorb an error in its body. -/
private def onList (xs : Term) (container : String) (run : String → PrintM String) : PrintM String := do
  if let some items := xs.sequence then
    return s!"({items}.bind (fun {container} => {← run container}))"
  if xs.runtime then
    let items := s!"(Cel.Iteration.items? {xs.paren})"
    return Guard.close xs.guards s!"({items}.bind (fun {container} => {← run container}))" "none"
  return Guard.close xs.guards (← run s!"(Cel.toList {xs.paren})") "none"

/-- Sequence each visited element once. In a filtered map only selected
elements reach the transform, in the order used by the certificate. -/
private def traverse (op binder container : String) (t : Ty) (xs pred : Term)
    (rest : List Term) : PrintM Term := do
  let binder := if xs.ty.iterator == .bool && !xs.runtime then
      s!"({binder} : Bool)" else binder
  let transform := fun (source : String) (p : Term) =>
    let result := if t.element.packed then Guard.close p.guards (p.pack t.element) "none"
      else if p.ty == .bool && !p.runtime then p.asOption
      else Guard.close p.guards s!"some {p.castTo t.element}" "none"
    let fn := if xs.runtime then "Cel.mapItems " ++ source else source ++ ".mapM"
    s!"({fn} (fun {binder} => {result}))"
  let items ← onList xs container fun source => do
    if op == "map" && rest.isEmpty then return transform source pred
    let fn := if xs.runtime then "Cel.filterItems " ++ source else source ++ ".filterM"
    let filtered := s!"({fn} (fun {binder} => {pred.asOption}))"
    let value :: _ := rest | return filtered
    let selected ← alloc "selected"
    return s!"({filtered}.bind (fun {selected} => {transform selected value}))"
  computedList t items

private def iterate (refinement : Bool) (op binder : String) (t : Ty) (xs : Term) (ys : List Term) : PrintM Term := do
  let pred :: rest := ys | throw "missing comprehension body"
  let seq := xs.paren
  let keys := xs.ty matches .hinted .. | .map ..
  -- In a batch traversal, keep lookups such as m[k] under the binder k.
  let keyLookup := (keys || xs.runtime) && ys.any (fun y => y.guards.any (·.kind == .lookup))
  let container ← alloc "elements"
  let one := op == "exists_one" || op == "existsOne"
  let strict := xs.runtime || xs.hasBind || (xs.sequence.isSome && !xs.total)
  let mut outcome := none
  if op == "map" || op == "filter" then
    if strict || shared xs || ys.any shared || keyLookup || (op == "map" && t.element.packed) then
      return ← traverse op binder container t xs pred rest
  else if strict || !pred.total then
    let fn := if one then "Cel.existsOne" else s!"Cel.quantify {op == "all"}"
    let e ← onList xs container fun source =>
      pure s!"({fn} {source} (fun {binder} => {pred.asOption}))"
    if strict || xs.sequence.isSome || (one && (usesOutcome pred || keyLookup)) then return Term.ofOutcome e
    outcome := some e
  let quant := fun (q body : String) =>
    if Protobuf.Codegen.isPlainIdent seq then s!"{q} {binder} ∈ {seq}, {body}"
    else s!"(let {container} := {seq}; {q} {binder} ∈ {container}, {body})"
  if op == "all" || op == "exists" then
    let (q,r) := if op == "all" then ("∀","∃") else ("∃","∀")
    let result := Term.prop (quant q pred.yes) 5 xs.guards
    -- Keep direct propositions for proofs. An enclosing condition can
    -- use the shared outcome instead of duplicating both predicates.
    if refinement && pred.total then return result
    return {result with negative := some (quant r pred.no), outcome}
  -- A proof consumed by Option.get must remain in its own binder.
  -- Nested all/exists close their guards locally and are safe to hoist.
  let bodyValue := fun (p : Term) => do
    let val ← asValue p
    if val.guards.any (·.kind == .lookup) then
      throw s!"dependent lookup in {op} body cannot leave its scope"
    return val
  let mut gs := xs.guards
  let mut values := if keys then s!"(Cel.toList {seq})" else seq
  let mut filter := none
  if op != "map" || !rest.isEmpty then
    let test ← bodyValue pred
    if !test.guards.isEmpty then
      let valid := test.defined
      gs := gs ++ [← guardFor (protect (quant "∀" valid)) .shared]
    let condition := test.text
    let body := s!"(fun {binder} => {condition})"
    if one then return {Term.prop s!"{values}.countP {body} = 1" 50 gs with outcome}
    values := s!"({values}.filter {body})"
    filter := some condition
  if op == "map" then
    let val ← bodyValue (rest.headD pred)
    unless val.guards.isEmpty do
      let valid := val.defined
      let ok := match filter with
        | none => valid
        | some f => s!"{f} → {valid}"
      gs := gs ++ [← guardFor (protect (quant "∀" ok)) .shared]
    values := s!"({values}.map (fun {binder} => {val.castTo t.element}))"
  if keys || (xs.ty matches .seq _ true) then values := values ++ ".toArray"
  return Term.value values t gs

private def pairs (t : Ty) : List Term → PrintM (List String)
  | [] => return []
  | k::v::rest => do
    let key := if t.iterator == .operand then k.paren else k.castTo t.iterator
    return s!"({key}, {v.text})" :: (← pairs t rest)
  | [_] => throw "missing value in map"

public def fallback (f : Field) : String :=
  if !f.protobuf then "default" else
  match f.ty with
  | .msg .. | .timestamp | .duration => "{}"
  | .enum name => "_root_." ++ qualified (name.splitOn ".") ++ ".«Default.Value»"
  | _ => "_root_.Inhabited.default"

public def implicitHas (t : Ty) (direct : String) : String :=
  match t with
  | .seq .. | .map .. | .string => "!" ++ direct ++ ".isEmpty"
  | .bytes => direct ++ ".size != 0"
  | .f32 | .f64 => direct ++ ".toBits != 0"
  | .enum _ => direct ++ ".toInt32 != 0"
  | .bool => direct
  | _ => direct ++ " != 0"

public structure FieldView where
  value : String
  present : String
  receiver : Option String := none

public abbrev Views := List (String × FieldView)

public def protobufView (f : Field) (storage : String) : FieldView := Id.run do
  let name := ident f.name
  let option := if f.oneof.isSome then
    s!"(match {storage} with | some (.{name} v) => some v | _ => none)" else storage
  let explicit := f.optional || f.oneof.isSome
  let present := if f.oneof.isSome && !f.soleArm then s!"({storage}.any (· matches .{name} _))"
    else if explicit then storage ++ ".isSome"
    else if f.implicitPresence then protect (implicitHas f.ty storage)
    else "true" -- Required scalar in a present proto2 message, including zero.
  let value := if f.ty == .f32 then
      if explicit then s!"(({option}.map Float32.toFloat).getD (Float.ofBits 0))"
      else storage ++ ".toFloat"
    else if f.oneof.isSome then s!"(match {storage} with | some (.{name} v) => v | _ => {fallback f})"
    else if explicit then s!"({storage}.getD {fallback f})" else storage
  let receiver := if f.ty matches .msg .. then some option else none
  return ⟨value,present,receiver⟩

private def FieldView.term (v : FieldView) (ty : Ty) (gs : List Guard) (presence : Bool) : Term :=
  if presence then Term.value v.present .bool gs
  else {Term.value v.value (if ty == .f32 then .f64 else ty) gs with receiver := v.receiver}

public def FieldView.project (x : String) (receiver : Option String) (f : Field) : FieldView := Id.run do
  let field := ident (f.oneof.getD f.name)
  let v := protobufView f (x ++ "." ++ field)
  let some o := receiver | return v
  let child := protobufView f ("parent." ++ field)
  let present := s!"(match {o} with | none => false | some parent => {child.present} : Bool)"
  let value := if f.ty == .f32 then
      s!"(({o}.map (fun parent => {child.value})).getD (Float.ofBits 0))"
    else v.value
  return {v with present,value}

private inductive View where
  | value | contextual | inferred | independent | receiver | present | nullTest (unequal : Bool)

-- The absent branch of cel_field% must still typecheck all consumers.
-- Keep the collection spine. An unnamed intermediate has no fields, and
-- a missing enum still needs a carrier with a toInt32 projection.
private def absentCarrier : Ty → Ty
  | .seq t l => .seq (absentCarrier t) l
  | .hinted t .. => .seq (absentCarrier t)
  | .map k t => .map k (absentCarrier t)
  | .path .. | .unknown | .operand | .enum _ => .i64
  | t => t

private def fieldValue (x : Term) (f : Field) (view : View) (batch computed : Bool) : PrintM Term := do
  -- Field macros consume a Lean value. Materialize checked propositions
  -- before collecting their guards and give literals a receiver type.
  let x ← asValue x
  let receiver := if x.literal || x.isSize then x.atWidth else x.paren
  let presence := view matches .present
  let gs := x.guards
  let checkedPresence := fun key =>
    Term.ofOutcome (Guard.close gs s!"(cel_has?% {receiver} {key})" "none")
  if x.ty matches .map .. | .hinted .. then
    if presence && batch then return checkedPresence (ident f.name)
    let access := if x.runtime || computed || (batch && checkedMap x.ty) then
        s!"(Cel.HintedLookup.get? {x.paren} {quote f.name})"
      else s!"({x.paren}[{quote f.name}]?)"
    if presence then return Term.value (access ++ ".isSome") .bool gs 1022
    let result ← lookup access (elementStorage x.ty.element f.ty) gs
    return {result with deferred := x.runtime}
  if f.protobuf then
    return (FieldView.project x.paren x.receiver f).term f.ty gs presence
  -- Descriptor-free paths use the same protobuf projection names. Map
  -- selections above are literal string keys and must stay unmodified.
  let field := Protobuf.Codegen.sanitizeFieldName f.name
  let name := ident field
  let direct := x.paren ++ "." ++ name
  -- A batch hint describes the CEL value. Resolve storage and default
  -- getters on the actual Lean receiver, including at the end of a path.
  if x.runtime || batch then
    let key := if field == f.name then name else name ++ " " ++ quote f.name
    if presence then return checkedPresence key
    return ← checkedValue s!"cel_field% {receiver} {key} ({absentCarrier f.ty})" f.ty gs
  if let some group := f.oneof then
    let sum := s!"{x.paren}.{ident group}"
    if presence then return Term.value s!"{sum}.any (· matches .{name} _)" .bool gs 1022
    return Term.value s!"(match {sum} with | some (.{name} v) => v | _ => {fallback f})" f.ty gs
  if presence then
    if f.optional then return Term.value (direct ++ ".isSome") .bool gs
    if f.implicitPresence then
      let test := implicitHas f.ty direct
      return Term.value (protect test) .bool gs
    return Term.value (x.paren ++ "." ++ ident ("has_" ++ field)) .bool gs
  -- Only the untyped, single-expression CLI assumes protobuf getters.
  if !f.optional && f.ty == .unknown && view matches .receiver then
    return Term.value (x.paren ++ "." ++ ident (field ++ "D")) f.ty gs
  return Term.value (if f.optional then s!"({direct}.getD {fallback f})" else direct) f.ty gs

private structure Scope where
  refinement : Bool
  directGuards : Bool
  batch : Bool
  root : String
  clock : String
  bound : List (String × Term) := []
  views : Views := []
  receivers : List Ty := []

-- Only required fields distinguish a missing parent from its protobuf
-- default in a presence test. Keep the receiver for those message types
-- across collection boundaries, just as for a conditional receiver.
private def requiredParents : Checked → List Ty
  | .node (.call "has" ..) _ [.node (.select ..) _ [x] (some f) ..] .. =>
    if f.protobuf && !f.optional && f.oneof.isNone && !f.implicitPresence
      then x.ty :: requiredParents x else requiredParents x
  | .node _ _ xs .. => xs.flatMap requiredParents

private def Scope.store (env : Scope) (p : Term) : Term :=
  if env.receivers.contains p.ty then {p with text := p.storage, prec := 1024} else p

private def Scope.read (env : Scope) (p : Term) : Term :=
  if env.receivers.contains p.ty then p.message else p

-- Elements of native repeated and map fields are always present.
private def Scope.input (env : Scope) (p : Term) : Term :=
  if !env.receivers.contains p.ty.element then p else
  let f := if p.ty matches .map .. then "(fun _ => some)" else "some"
  {p with text := s!"({p.paren}.map {f})", prec := 1024}

/-- A computed collection can require strict sequencing before a
quantifier. Use the value certificate in that case. -/
public def Checked.computedSequence : Checked → Bool
  | .node (.call "dyn" none _) _ [x] .. => x.computedSequence
  | .node (.call "_+_" ..) (.seq ..) .. | .node (.call "_?_:_" ..) (.seq ..) .. => true
  | .node (.call "map" ..) .. | .node (.call "filter" ..) .. => true
  | .node (.list _) (.seq ..) xs .. => xs.any fun x => !(x.source matches .literal _)
  | _ => false

private def path? : Expr → Option String
  | .ident "this" => some ""
  | .call "dyn" none [r] => path? r
  | .select r key _ => (path? r).map (· ++ key ++ ".")
  | _ => none
termination_by structural e => e

-- Absolute CEL identifiers still denote free names under a comprehension.
-- Reserve exactly the Lean spelling that will be emitted.
private def baseName (name : String) := (name.dropPrefix ".").toString

-- A conditional arm can give an adjacent literal its type directly. An
-- iterator body cannot do that, since an empty traversal erases the body.
private def suppliesType : Checked → Bool
  | .node (.list _) _ (x::_) .. => suppliesType x
  | .node (.map _) _ (k::v::_) .. => suppliesType k && suppliesType v
  | .node e .. => e matches .literal .. | .ident .. | .select ..

private def emptyLiteral (env : Scope) (view : View) (ty : Ty) : Term := Id.run do
  let text := if ty matches .map .. then "Std.HashMap.ofList []" else "#[]"
  let implicit := Term.value text ty [] (if ty matches .map .. then 1022 else 1024)
  -- A sibling with a sparse iterator supplies its actual Lean carrier.
  if view matches .inferred then return implicit
  if let some carrier := annotation none ty then
    return Term.value s!"({text} : {carrier})" ty
  -- A null test can erase a field comparison but retain its guards. Keep
  -- the known collection shape and defer just the unnamed field type.
  if let some shape := annotation (some "α") ty then
    return Term.value s!"(Cel.emptyLiteral (fun α => {shape}))" ty
  return implicit
where
  annotation (opaqueTy : Option String) : Ty → Option String
    | .seq t l => do return (if l then "List" else "Array") ++ " " ++ protect (← annotation opaqueTy t)
    | .map k t => do
      let key ← if k == .operand then pure "Cel.LiteralKey" else annotation opaqueTy k
      return s!"Std.HashMap ({key}) ({← annotation opaqueTy t})"
    | .option t => do return "Option " ++ protect (← annotation opaqueTy t)
    | t@(.msg source decl) => do
      if view matches .contextual then none
      -- The surrounding refinement can itself have this name. Anchor
      -- protobuf references while keeping standalone type names relative.
      let name := match decl with
        | none => source
        | some d =>
          let n := qualified (d.components.map (·.toString (escape := false)))
          if env.refinement || !env.views.isEmpty then "_root_." ++ n else n
      return if env.receivers.contains t then "Option " ++ protect name else name
    -- Independent comparisons never provide a Lean type for an empty
    -- nested container. No element of this fallback type is constructed.
    | .path .. | .hinted .. | .operand => if view matches .independent then some "Int64" else opaqueTy
    | .hole | .unknown => if view matches .independent then some "Int64" else none
    | t => some t.label

private def literalStorage (t : Ty) (items : List Term) : PrintM (Ty × List Term) := do
  let isValue := fun i => !(t matches .map ..) || i % 2 == 1
  let vs := items.zipIdx.filterMap fun (p,i) => if isValue i then some p else none
  let domain := t.element
  let elem := Term.commonStorage domain vs
  let ty := match t with
    | .map k _ => Ty.map k elem
    | .seq _ l => Ty.seq elem l
    | _ => t
  -- A concrete Bool sibling requires a Boolean value. Check each
  -- uncertain operand before packing, keeping failure distinct from false.
  let requireBool := domain == .bool && elem == .tagged && vs.any (fun v => v.ty == .bool && !v.runtime)
  let items ← items.mapIdxM fun i p => do
    if !isValue i then return p
    storeAs (← if requireBool then argument p .bool else pure p) elem
  return (ty,items)

-- A hint cannot rule out optional storage at either the container or
-- the element boundary, even after a lookup or a comprehension.
private def storageQuery (batch : Bool) (needle items : Checked) : Bool :=
  runtimeQuery batch needle items || needle.fromField || items.fromField ||
    (batch && checkedMap items.ty)

private def lower (env : Scope) : Nat → View → Checked → PrintM Term
  | 0, _, _ => throw "CEL traversal depth"
  | n+1, view, tree@(.node source ty args field ..) => do
    let visit := fun (scope : Scope) (mode : View) (child : Checked) => do
      let value ← lower scope n mode child
      -- Indexing and binding a computed sequence can expose an enum just
      -- like a direct read. Project it before dispatching on actual storage.
      let value := if child.fromField && (value.ty matches .enum _) then
          {value with text := ({value with fromField := true} : Term).atWidth, ty := .i64, prec := 1024}
        else if scope.batch && (value.ty matches .option _) && value.ty.enumView != value.ty then
          {value with text := value.projectEnums false, ty := value.ty.enumView, prec := 1024}
        else value
      -- An empty transform or concatenation has the same context as an
      -- empty literal. Retain its evaluation guards even if its type is open.
      let empty := child.empty
      let term := if empty && (child.sparse || (mode matches .inferred)) then
          {emptyLiteral scope mode value.ty with guards := value.guards}
        else value
      -- Batch durations enter CEL via the signed nanosecond adapter.
      -- Raw protobuf comparisons still use the full duration.
      let adapt := scope.batch && term.ty == .duration
      return {term with deferred := term.deferred || child.lateBound scope.batch || adapt
                        fromField := term.fromField || child.fromField, empty}
    let emit := visit env .value
    -- A comparison or a Boolean literal may be printed as a proposition.
    -- Value overloads take Bool, including in receiver position.
    let value := fun x => do asValue (← emit x)
    let independent := fun x => do asValue (← visit env .independent x)
    let predicate := fun (scope : Scope) (x : Checked) => do
      asPredicate scope.batch x (← visit scope .value x)
    let test := predicate env
    let provides := fun (x : Checked) => (x.sparse || x.ty.hasHint || x.fromField) && !x.empty
    let sibling := fun (target : Ty) (inferred : Bool) (child : Checked) =>
      visit env (if target.packed || (inferred && (target.hasHint || target.resolved false)) then .independent
        else if (view matches .inferred) || (inferred && !child.sparse) then .inferred
        else if view matches .independent then .independent
        else if view matches .contextual then .contextual else .value) child
    if let .call "dyn" none _ := source then
      let [x] := args | throw "expected dyn operand"
      return ← lower env n view x
    if let .nullTest unequal := view then
      if let (.call "_?_:_" ..,[c,a,b]) := (source,args) then
        return ← conditional .bool (← test c) (← lower env n view a) (← lower env n view b)
      let p ← asValue (← emit tree)
      -- Neither a nominal alias nor a descriptor-free field hint tells
      -- us whether the actual Lean value has an Option wrapper.
      if env.batch && (p.runtime || ty.needsBatchEq) then
        return equalityResult unequal p.guards s!"Cel.CelEq.equal? {p.paren} {Ty.null.label}.null"
      if ty == .unknown then
        return Term.prop (p.paren ++ (if unequal then " ≠ none" else " = none")) 50 p.guards
      -- A missing protobuf message reads as its default object. Presence
      -- is observable via has(), but only a bare Lean Option can be null.
      if ty matches .option _ then
        let present := Term.value (p.paren ++ ".isSome") .bool p.guards
        return if unequal then present else present.negated
      return Term.prop (if unequal != (ty == .null) then "True" else "False") 1024 p.guards
    match source,args with
    | .literal v,_ => return literal v
    | .ident name,_ =>
      if let some binder := env.bound.lookup name then
        return env.read (if binder.ty == .unknown then
          {Term.value binder.text ty with deferred := binder.deferred} else binder)
      let text := if name == "this" then env.root
        else if name == "now" then env.clock else ident (baseName name)
      return env.input (Term.value text ty)
    | .select _ name _,[x] =>
      if !env.views.isEmpty && (env.bound.lookup "this").isNone then
        if let some parent := path? x.source then
          if let some v := env.views.lookup (parent ++ name) then
            return env.input (v.term ty [] (view matches .present))
      let some f := field | throw "missing field view"
      let p ← fieldValue (← visit env .receiver x) f view env.batch x.composedField
      return if x.ty matches .map .. then env.read p else env.input p
    | .list [],_ | .map [],_ => return emptyLiteral env view ty
    | .list _,_ =>
      let items ← args.mapM (sibling ty.element (args.any provides))
      let (ty,values) ← literalStorage ty (← items.mapM fun p => env.store <$> asValue p)
      let terms := values.map (·.text)
      let result := Term.value ("#[" ++ String.intercalate ", " terms ++ "]") ty (values.flatMap (·.guards))
      if items.any (·.runtime) || !(ty matches .seq .bool _) || !tree.computedSequence then return result
      let exprs := String.intercalate ", " (items.map (·.asOption))
      return {result with sequence := some s!"(_root_.List.mapM _root_.id [{exprs}])"}
    | .map _,_ =>
      let sparseValue := args.zipIdx.any fun (x,i) => i % 2 == 1 && provides x
      let items ← args.mapIdxM fun i x => do
        asValue (← if i % 2 == 1 then sibling ty.element sparseValue x else emit x)
      -- Filtering a packed map exposes LiteralKey even if the source
      -- key domain was concrete. Choose the key representation once for
      -- all entries, including singletons stored beside other maps.
      let pack := ty.iterator == .operand || (items.zip args).zipIdx.any fun ((p,x),i) =>
        i % 2 == 0 && (p.runtime || x.dynamicKey env.batch)
      let ty := if pack then Ty.map .operand ty.element else ty
      let values ← items.mapIdxM fun i p => do
        if i % 2 == 1 then return env.store p
        if !pack then return p
        checkedValue s!"(Cel.MapKeyValid.key? {p.atWidth}).bind Cel.LiteralKey.of?" .operand p.guards
      let (ty,values) ← literalStorage ty values
      let items ← pairs ty values
      return Term.value ("Std.HashMap.ofList [" ++ String.intercalate ", " items ++ "]")
        ty (values.flatMap (·.guards)) 1022
    | .call "has" none _,[x] => lower env n .present x
    | .call "contains" (some _) _,[y,x] | .call "@in" ..,[x,y] =>
      -- Both spellings search sequences identically. An ambiguous
      -- receiver still needs the method overload (strings, never maps).
      let seq := (y.ty matches .seq ..) && !y.sparse
      let dynamic := storageQuery env.batch x y ||
        (env.batch && seq && (x.ty == .null || x.ty.needsBatchEq || y.ty.needsBatchEq))
      let arg := if env.batch && (x.sparse || y.sparseItems || dynamic) then independent else value
      if (source matches .call "contains" ..) && !seq then
        return ← builtin env.batch "contains" ty y.source [← arg y, ← arg x]
      membership (← arg x) (← arg y) env.batch dynamic
    | .call op (some _) (.ident v :: _),x :: ys =>
      if comprehension op then
        -- A deferred binder sees only its Lean carrier. Convert enum
        -- leaves to numbers while the receiver still supplies the domain.
        let seq := iterationSource (← value x) (projectSequence := env.batch)
        -- Check both the key domain and nested values before iteration.
        let seq := {seq with deferred := seq.deferred || (env.batch && (x.isDyn || checkedMap seq.ty))}
        if x.source.emptyCollection then
          -- The receiver may fail, even when its body cannot run.
          if ty == .bool then return Term.prop (if op == "all" then "True" else "False") 1024 seq.guards
          return {emptyLiteral env .value ty with guards := seq.guards}
        let binder ← alloc v
        let item := {Term.value binder seq.ty.iterator with deferred := seq.runtime}
        let scope := {env with bound := (v,item) :: env.bound}
        let body ← ys.mapIdxM fun i y =>
          if op == "map" && i+1 == ys.length then env.store <$> visit scope .value y else predicate scope y
        let ty := if op == "filter" then Ty.seq (elementStorage item.ty ty.element)
          else if op == "map" then Ty.seq (Term.commonStorage ty.element (body.getLast?.toList))
          else ty
        return ← iterate env.refinement op binder ty seq body
      builtin env.batch op ty x.source (← args.mapM value)
    | .call "!_" ..,[x] =>
      -- Keep the direct predicate, but share its definedness with any consumer.
      let p := (← test x).negated
      if env.directGuards || p.total || p.outcome.isSome then return p
      return {p with outcome := some p.asOption}
    | .call "_?_:_" ..,[c,a,b] =>
      let arm := fun (other : Checked) => visit env
        (if ty.packed || (other.fromField && (ty.hasHint || ty.resolved false)) then .independent
          else if other.sparse || other.fromField then .inferred
          else if suppliesType other then .contextual else .value)
      let cond ← test c
      let l ← arm b a
      let r ← arm a b
      let ty := Term.commonStorage ty [l,r]
      -- Select the stored value before asking for its truth value. In
      -- particular a sparse Bool arm may be null, even beside a literal.
      if ty == .tagged || (ty == .bool && (l.runtime || r.runtime)) then
        conditional .tagged cond (← asValue l) (← asValue r)
      else conditional ty cond l r
    | .call "_[_]" ..,[x,i] =>
      let dynamic := storageQuery env.batch i x
      let arg := if dynamic then independent else value
      return env.read (← index (← arg x) (← arg i) ty x.direct dynamic)
    | .call op none _,[x,y] =>
      match op with
      | "_&&_" | "_||_" => return logical (op == "_&&_") (← test x) (← test y)
      | "_==_" | "_!=_" =>
        if x.ty == .null || y.ty == .null then
          -- A successful null computation has only one possible value.
          -- Keep its guards even if the opposite operand is also null.
          let (z,a) := if x.ty == .null && !nullLit y.source then (x,y) else (y,x)
          let gs := (← emit z).guards
          let test ← lower env n (.nullTest (op == "_!=_")) a
          if gs.isEmpty then return test
          if test.outcome.isSome then return Term.ofOutcome (Guard.close gs test.asOption "none")
          return {test with guards := gs ++ test.guards}
        let actual := fun (p : Checked) => p.ty.needsBatchEq || p.fromField
        let dynamic := env.batch && (actual x || actual y || dynamicEquality x y)
        -- Heterogeneous equality imposes no Lean unification between
        -- the operands. Nested empty literals need their own carriers.
        let operand := if env.batch && (dynamic || x.sparseItems || y.sparseItems ||
          x.ty.hasHint || y.ty.hasHint) then visit env .independent else emit
        comparison op x.direct y.direct (← operand x) (← operand y) dynamic
      | "_<_" | "_>_" | "_<=_" | "_>=_" => comparison op x.direct y.direct (← emit x) (← emit y)
      | "_+_" | "_-_" | "_*_" | "_/_" | "_%_" =>
        -- Packing selects its instance before the other operand can
        -- supply a type for an empty map or list inside this operand.
        let pack := env.batch && (ty matches .seq ..) && (tree.fromField || ty.hasHint)
        let operand := if pack then independent else value
        arithmetic op tree (← operand x) (← operand y)
      | _ => builtin env.batch op ty x.source (← args.mapM value)
    | .call op ..,x :: _ => builtin env.batch op ty x.source (← args.mapM value)
    | _,_ => throw "invalid checked expression"

-- Empty literals can inherit nominal types from other parts of the tree,
-- including from an expression under a binder that will be erased.
private def carrierNames : Checked → List String
  | .node e ty args .. =>
    let rest := args.flatMap carrierNames
    if (e matches .list [] | .map []) ||
        ((binder? e).isSome && args.head?.any (·.source.emptyCollection)) then
      identifiers ty.label ++ rest
    else rest

public def translate (tree : Checked) (binder := "x") (clock := "evaluationTimestamp")
    (reserved : List String := []) (views : Views := [])
    (subject : Option String := none) (directGuards := false) (batch := false) : Except String Translation := do
  let used := fold (fun e xs => match e with | .ident v => [baseName v] | _ => xs.flatten) tree.source
  let free := (freeNames tree.source).filter (fun k => k != "this" && k != "now")
  let parts := binder.splitOn "."
  if parts.any (fun s => s.isEmpty || s.contains '»' || s.contains '«' || s.contains '\n') then
    throw "invalid Lean binder"
  -- Protect global names in generated terms from both the outer binder
  -- and comprehension variables, including Lean's root namespace.
  let fixed := [clock,"default"] ++ predicateNames ++ reserved ++ carrierNames tree
  let root := if parts.length == 1 then ident (fresh (used ++ fixed) binder)
    else qualified parts
  let injected := subject.toList ++ views.flatMap fun (_,v) => v.value :: v.present :: v.receiver.toList
  let ambient := ["this","rules","request","principal"] ++
    (root :: fixed ++ free ++ injected).flatMap identifiers
  let scope : Scope := ⟨subject.isSome,directGuards,batch,subject.getD root,clock,[],views,requiredParents tree⟩
  let (code,_) ← (do
    let p ← lower scope (depth tree.source * 2 + 1) .value tree
    -- The importing module determines the result of an unhinted field
    -- read. Check it as a Boolean here just as under !, && and ||.
    if tree.ty == .bool || tree.ty == .tagged ||
        (batch && tree.fromField && (tree.ty matches .unknown | .operand)) then
      asPredicate batch tree p
    else pure p : PrintM Term).run ambient
  if !code.guards.isEmpty && code.sort == .term then
    throw "expression with indexing/arithmetic guards must be boolean-valued"
  let warnings := free.mergeSort.map fun k =>
    let name := ident (baseName k)
    let rendering := if name == k then "kept verbatim" else s!"rendered as {quote name}"
    s!"free identifier {quote k} {rendering}; it must resolve in the Lean context of the generated code"
  return {binder := root,code,warnings}

end Protovalidate.Codegen.CEL
