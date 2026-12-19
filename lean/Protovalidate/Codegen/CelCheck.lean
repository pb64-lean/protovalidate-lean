module

public import Protovalidate.Codegen.Types
public import Protovalidate.Codegen.CelParser
import Protovalidate.Cel.Regex
import Protovalidate.Cel.Time

namespace Protovalidate.Codegen.CEL

open Cel.Source

public def comprehension (op : String) : Bool :=
  ["all","exists","exists_one","existsOne","map","filter"].contains op

public def freeNames : Expr → List String := fold fun e children =>
  match e, children with
  | .ident x, _ => [x]
  | .call op (some _) (.ident v :: _), receiver :: _ :: bodies =>
    if comprehension op then (receiver ++ (bodies.flatten.filter (· != v))).eraseDups
    else children.flatten.eraseDups
  | _, _ => children.flatten.eraseDups

private def Ty.require (a : Ty) (expected : Ty) : Except String Unit := do
  unless a == expected || a == .unknown || a.runtime do throw s!"expected {expected}, got {a}"

private def Ty.bounds : Ty → Option (Int × Int)
  | .i32 | .enum _ => some (-(2^31), 2^31-1)
  | .i64 => some (-(2^63), 2^63-1)
  | .u32 => some (0, 2^32-1)
  | .u64 => some (0, 2^64-1)
  | _ => none

-- Compute constants only for admission. Division and remainder keep their
-- evaluation guards, and the certificate always sees the original syntax.
private def intLiteral : Expr → Option Int
  | .literal (.signed v) => some v
  | .literal (.unsigned v) => some v
  | .call "dyn" none [e] => intLiteral e
  | .call "-_" none [e] => Neg.neg <$> intLiteral e
  | .call "_+_" none [x,y] => (· + ·) <$> intLiteral x <*> intLiteral y
  | .call "_-_" none [x,y] => (· - ·) <$> intLiteral x <*> intLiteral y
  | .call "_*_" none [x,y] => (· * ·) <$> intLiteral x <*> intLiteral y
  | _ => none
termination_by structural e => e

private def inRange (t : Ty) (n : Int) : Except String Unit := do
  if let some (lo,hi) := t.bounds then
    unless lo ≤ n && n ≤ hi do throw s!"{n} outside {t} range [{lo}, {hi}]"

private def checkLiteral (x : Checked) (arg : Expr) : Except String Unit := do
  if x.direct then
    if let some n := intLiteral arg then inRange x.ty n

-- Membership compares the subject with list elements or map keys.
-- dyn is transparent both around a collection and around each literal.
private def checkMembers (x : Checked) : Expr → Except String Unit
  | .call "dyn" none [e] => checkMembers x e
  | .list es => es.forM (checkLiteral x)
  | .map entries => entries.forM fun (k,_) => checkLiteral x k
  | _ => pure ()
termination_by structural e => e

private def isArithmetic (op : String) : Bool :=
  ["_+_","_-_","_*_","_/_","_%_"].contains op

-- A dynamic comparison or search cannot establish the other operand's storage
-- domain, even when the compared values are inside collection literals.
-- Conversions and predicates have a fixed result type of their own.
private def dynamicValue : Expr → Bool := fold fun e xs =>
  match e,xs with
  | .call "dyn" ..,_ => true
  | .list ..,_ | .map ..,_ => xs.any id
  | .call "_?_:_" ..,[_,a,b] => a || b
  | .call op none _,_ => isArithmetic op && xs.any id
  | .call "map" ..,_ => xs.getLast?.getD false
  | .call "filter" ..,a::_ | .call "_[_]" ..,a::_ | .select ..,a::_ => a
  | _,_ => false

-- The hint collector and checker must agree about where a literal can
-- store its scalar elements independently, including nested literals.
private def mixedArguments (op : String) (args : List Expr) : Bool :=
  op == "dyn" || ((op == "_==_" || op == "_!=_") && args.any dynamicValue)

-- The checker can leave the storage carrier open only when the printer
-- validates the key's actual domain before constructing the map.
public def Checked.dynamicKey (x : Checked) (batch : Bool) : Bool :=
  x.sparse || (batch && (!x.ty.key || dynamicValue x.source))

public def dynamicEquality (x y : Checked) : Bool :=
  let openDomain := fun (t : Ty) => t.needsBatchEq || (t matches .seq .. | .map .. | .hinted ..)
  -- A nominal batch input can name a collection through a Lean def.
  -- An empty literal needs only the actual receiver's emptiness test.
  let emptyAlias := fun (a b : Checked) => (a.ty matches .msg .. | .path ..) && b.empty
  x.isDyn || y.isDyn ||
    emptyAlias x y || emptyAlias y x ||
    ((openDomain x.ty || openDomain y.ty) && (dynamicValue x.source || dynamicValue y.source))

private def arithmetic (op : String) (x y : Checked) (batch : Bool) : Except String Ty := do
  let a := x.ty.wide
  let b := y.ty.wide
  if a.runtime || b.runtime then return .operand
  if a.numeric && b.numeric && a == b && (op != "_%_" || a.integral) then
    if let some n := intLiteral (.call op none [x.source,y.source]) then inRange a n
    return a
  -- A provisional list describes the indexed value. Its iterator may
  -- actually be a scalar key. Try an overload without committing to it.
  let runtime := batch && (dynamicValue x.source || dynamicValue y.source || (x.sparse && y.sparse))
  let invalid : Except String Ty := if runtime then .ok .operand else
    .error s!"invalid operands for {op}: {a} and {b}"
  match op,a.asSequence b,b.asSequence a with
  | _, .unknown, _ | _, _, .unknown => return .unknown
  | "_+_", l@(.seq ..), r@(.seq ..) =>
    if let .ok t := l.promoted.unify r.promoted then return t
    if runtime && l.element.scalar && r.element.scalar then return .seq .tagged
    if batch && (x.sparse || y.sparse) then return .operand
    invalid
  | "_+_", .string, .string | "_+_", .bytes, .bytes => return a
  | "_+_", .timestamp, .duration | "_+_", .duration, .timestamp
  | "_-_", .timestamp, .duration => return .timestamp
  | "_-_", .timestamp, .timestamp | "_+_", .duration, .duration
  | "_-_", .duration, .duration => return .duration
  | _,_,_ => invalid

public def nullLit (e : Expr) : Bool := match e with
  | .literal .null => true
  | .call "dyn" none [e] => nullLit e
  | _ => false
termination_by structural e

private def compatible (a b : Ty) (inferred := false) : Bool :=
  if a.runtime || b.runtime then true else
  match a,b with
  | .hole,_ | _,.hole | .unknown,_ | _,.unknown => true
  | .seq x _,.seq y _ => compatible x y inferred
  | .map k x,.map l y => compatible k l inferred && compatible x y inferred
  -- [*] describes indexed values. Lean resolves the containers and keys.
  | .hinted x ..,.hinted y .. | .hinted x ..,.map _ y | .map _ x,.hinted y .. =>
    compatible x y inferred
  -- A solved hole can have non-null storage. A composed batch field may
  -- also store an Option even though its hint names a scalar.
  | .null,t | t,.null => t == .null || (inferred && t.nonNull)
  | _,_ => a == b || (a.numeric && b.numeric)
termination_by structural a

private def isOrder (op : String) : Bool :=
  ["_<_", "_>_", "_<=_", "_>=_"].contains op

private def isComparison (op : String) : Bool :=
  op == "_==_" || op == "_!=_" || isOrder op

-- In a key search the map's values supply no type evidence. In
-- particular, {'a': dyn(1)} still has statically known string keys.
private def dynamicKeys : Expr → Bool
  | .map entries => entries.any fun p => dynamicValue p.1
  | .call "_?_:_" _ [_,a,b] => dynamicKeys a || dynamicKeys b
  | e => dynamicValue e

private def dynamicSearch (needle items : Expr) : Bool :=
  dynamicValue needle || dynamicKeys items

-- A probe never constructs a key. Dispatch on the actual operands when
-- either is open, and keep the probe out of map storage inference.
public def runtimeQuery (batch : Bool) (needle items : Checked) : Bool :=
  needle.lateBound batch || (batch && (items.ty == .unknown || dynamicSearch needle.source items.source))

-- Check both operands before and after solving the empty-literal slots.
private def checkComparison (op : String) (x y : Checked) (inferred batch : Bool) : Except String Unit := do
  let deferred := (batch && !isOrder op && dynamicEquality x y) ||
    ((x.sparse || y.sparse) && (dynamicValue x.source || dynamicValue y.source))
  if op == "_==_" || op == "_!=_" then
    if x.ty == .null || y.ty == .null then return
    if x.nullable || y.nullable then throw "nullable conditional requires comparison with null"
  else
    for arg in [x, y] do
      unless (deferred && arg.sparse) || arg.ty.ordered || (arg.ty matches .unknown | .hole _) do
        throw s!"unordered type {arg.ty}"
  let nullable := inferred || x.composedField || y.composedField
  unless deferred || compatible (x.ty.compared y.ty) (y.ty.compared x.ty) nullable do
    throw s!"incomparable {x.ty} and {y.ty}"
  checkLiteral x y.source
  checkLiteral y x.source

-- Check call syntax before putting the receiver in operand position.
-- Only size and matches have both global and member overloads.
private def checkStyle (op : String) (member : Bool) : Except String Unit := do
  match op with
  | "size" | "matches" => pure ()
  | "dyn" | "has" | "int" | "uint" | "double" | "bool" | "string" | "bytes"
  | "timestamp" | "duration" =>
    if member then throw s!"{op} is a global function"
  | "!_" | "-_" | "@in" | "_[_]" | "_?_:_" | "_&&_" | "_||_" | "_+_" | "_-_" | "_*_" | "_/_"
  | "_%_" | "_==_" | "_!=_" | "_<_" | "_>_" | "_<=_" | "_>=_" =>
    if member then throw s!"invalid member operator {op}"
  | _ => unless member do throw s!"{op} requires a receiver"

-- Only inferred storage is adjusted. The original lookup or comparison
-- operand keeps its own carrier and the checked numeric conversion.
private def keyCarrier (demand : Ty) : Except String Ty := do
  if demand.wide == .f64 then return .i64
  unless demand.key || demand == .unknown || demand == .operand || (demand matches .hole _) do
    throw s!"invalid map key {demand}"
  return demand

private def variable? (e : Expr) : Option String := match e with
  | .ident name => some name
  | .call "dyn" none [x] => variable? x
  | _ => none
termination_by structural e

-- A dynamic needle can belong to a different scalar domain from every
-- element. An unresolved iterator's domain is supplied by Lean.
private def deferredSearch (batch : Bool) (needle items : Checked) : Bool :=
  (batch && needle.ty == .null) ||
  (needle.sparse && (items.sparseItems || items.empty)) ||
  ((batch || needle.sparse || items.sparseItems) && dynamicSearch needle.source items.source)

private def checkCall (op : String) (xs : List Checked) (nullUse : Bool) (inferred := false)
    (batch := false) :
    Except String Ty := do
  let x::rest := xs | throw s!"{op} requires an operand"
  let a := x.ty
  let dynamic := batch && (x.isDyn || x.lateBound batch)
  let runtime := x.sparse || dynamic
  let time := batch && (a == .timestamp || a == .duration)
  if isComparison op then
    let [y] := rest | throw s!"{op} requires two operands"
    checkComparison op x y inferred batch
    return .bool
  match op,rest with
  | "dyn", [] => return a
  | "!_", [] =>
    unless a == .bool || dynamic do throw "logical not requires Bool"
    return .bool
  | "-_", [] =>
    unless a.wide == .f64 || a.wide == .i64 || dynamic do
      throw "unary minus requires a signed integer or double"
    if let some n := intLiteral x.source then inRange a.wide (-n)
    return a.wide
  | "_&&_", [y] | "_||_", [y] => a.require .bool; y.ty.require .bool; return .bool
  | "_?_:_", [y,z] =>
    a.require .bool
    unless y.ty.resolved && z.ty.resolved do throw "unresolved conditional branch"
    if nullUse && y.ty == .null then return z.ty.promoted
    if nullUse && z.ty == .null then return y.ty.promoted
    return ← y.ty.promoted.unify z.ty.promoted
  | "_+_", [y] | "_-_", [y] | "_*_", [y] | "_/_", [y] | "_%_", [y] =>
    arithmetic op x y batch
  | "_[_]", [i] =>
    let query := runtimeQuery batch i x
    match a with
    | .map k v =>
      if query || k == .operand then return v
      discard <| keyCarrier i.ty
      unless k == .unknown || k == .hole || k.wide == i.ty.wide || i.ty == .unknown ||
          (k.integral && i.ty.numeric) do throw s!"expected map index {k}"
      return v
    | .seq t _ =>
      unless query || i.ty.numeric || i.ty == .unknown do throw "expected numeric index"
      return t
    | .hinted t .. =>
      unless query do discard <| keyCarrier i.ty
      return t
    | .unknown => return if dynamic then .operand else .unknown
    | _ => if dynamic then return .operand else throw s!"cannot index {a}"
  | "@in", [y] =>
    if batch && (y.isDyn || y.ty.runtime) && !(y.ty matches .map .. | .seq ..) then
      return .bool
    match y.ty with
    | .map k _ =>
      -- A comparison with an empty map never stores the needle as a key.
      if (k == .hole || inferred || dynamic) && a == .null then return .bool
      unless runtimeQuery batch x y || k == .operand do
        let key ← keyCarrier a
        unless k == .hole || a == .hole || a == .unknown ||
            ((batch || inferred) && k.integral && a.numeric) ||
            (a == key && (k == .unknown || k.wide == a.wide)) do
          throw s!"invalid map key {a} for {k}"
    | .hinted .. | .seq .. =>
      let elem := y.ty.memberType a
      unless deferredSearch batch x y || ((y.ty matches .hinted ..) && (a.key || a.numeric)) ||
          compatible (a.compared elem) elem inferred do
        throw s!"cannot search {a} in {y.ty}"
    | .unknown => pure ()
    | _ => throw s!"membership requires a collection, got {y.ty}"
    checkMembers x y.source
    return .bool
  | "size", [] =>
    unless runtime || (a matches .seq .. | .hinted .. | .map .. | .string | .bytes | .unknown) do
      throw s!"size of {a}"
    return .i64
  | "contains", [y] | "startsWith", [y] | "endsWith", [y] =>
    if op == "contains" && (x.field.any (·.declaredMap) || (x.source matches .map ..)) then
      throw "contains on a map"
    if dynamic then return .bool
    if x.sparse && y.sparse then return .bool
    if op == "contains" && (a matches .seq .. | .hinted ..) then
      let elem := a.element.compared y.ty
      unless deferredSearch batch y x ||
          compatible (y.ty.compared elem) elem inferred do
        throw "incompatible element type"
    else
      unless a == .unknown || a == .string || a == .bytes do throw s!"{op} on {a}"
      if a != .unknown then y.ty.require a
    return .bool
  | "matches", [y] =>
    unless dynamic do a.require .string
    let .literal (.string pattern) := y.source | throw "matches requires a string-literal pattern"
    unless Cel.Regex.accepts pattern do throw s!"unsupported RE2 pattern {quote pattern}"
    return .bool
  | "int", [] | "uint", [] | "double", [] =>
    unless runtime || a.numeric || a == .string || a == .unknown || (time && op == "int") do
      throw s!"invalid conversion {op}({a})"
    return if op == "int" then .i64 else if op == "uint" then .u64 else .f64
  | "string", [] =>
    unless runtime || time || a.numeric || [.bool,.string,.bytes,.unknown].contains a do throw s!"string({a})"
    return .string
  | "bool", [] =>
    unless runtime || [.bool,.string,.unknown].contains a do throw s!"bool({a})"
    return .bool
  | "bytes", [] =>
    unless runtime || [.string,.bytes,.unknown].contains a do throw s!"bytes({a})"
    return .bytes
  | "timestamp", [] | "duration", [] =>
    let target := if op == "timestamp" then Ty.timestamp else Ty.duration
    unless runtime || a == target || (batch && target == .timestamp && a.wide == .i64) do
      a.require .string
    if let .literal (.string s) := x.source then
      unless (if op == "timestamp" then Cel.timestampOk s else Cel.durationOk s) do
        throw s!"invalid {op} literal {quote s}"
    return target
  | "unique", [] =>
    if x.field.any (·.declaredMap) then throw "unique requires a sequence"
    unless dynamic || (a matches .seq .. | .hinted .. | .unknown) do throw s!"unique requires a sequence"
    return .bool
  | "isEmail", [] | "isHostname", [] | "isUri", [] | "isUriRef", []
  | "isIp", [] | "isIpPrefix", [] | "trim", [] | "lowerAscii", [] =>
    unless dynamic do a.require .string
    return if op == "trim" || op == "lowerAscii" then .string else .bool
  | "isInf", [] | "isNan", [] | "isFinite", [] =>
    unless dynamic do a.wide.require .f64
    return .bool
  | "isInf", [y] | "isIp", [y] | "isIpPrefix", [y] =>
    unless dynamic do a.wide.require (if op == "isInf" then .f64 else .string)
    unless op == "isIpPrefix" && (y.sparse || y.ty == .bool) do y.ty.wide.require .i64
    return .bool
  | "isIpPrefix", [v,b] => a.require .string; v.ty.wide.require .i64; b.ty.require .bool; return .bool
  | "isHostAndPort", [b] => a.require .string; b.ty.require .bool; return .bool
  | _,_ => throw s!"unsupported CEL call {op} with {xs.length} operands"

private def selectField (ctx : Context) (t : Ty) (key : String) : Except String Field := do
  match t with
  | .msg name _ | .path name => ctx.field name key
  | .unknown => ctx.field "" key
  -- Dot selection on a descriptor-free collection is a string-key lookup.
  | .hinted v .. => return { ty := v, name := key }
  | .map k v =>
    if k != .hole && k != .operand then k.require .string
    if v == .unknown then return ← ctx.field "" key
    return { ty := v, name := key }
  | _ => throw s!"cannot select field {key} on {t}"

private def readField (ctx : Context) (x : Checked) (name : String) : Except String Field := do
  if ctx.batch && x.sparse && !(x.ty matches .msg .. | .path .. | .hinted ..) then
    -- Presence on a wrapped map still has a known field type. Preserve
    -- it when a surrounding null test checks the entire operand.
    let rec mapValue : Ty → Ty
      | .option t => mapValue t
      | .map _ v => v
      | _ => .unknown
    return {name, ty := mapValue x.ty}
  selectField ctx x.ty name

-- A collection literal must have a single carrier at CEL width. This
-- constraint is stronger than heterogeneous equality of two collections.
private def literalType (map : Bool) (args : List Checked) (batch := false) (mixed := false) :
    Except String Ty := do
  let multiple := args.length > (if map then 2 else 1)
  -- A later packed sibling also permits earlier leaves to share storage.
  -- Decide once, across all values, before joining any pair.
  let allowTags := batch && multiple && (mixed || args.zipIdx.any fun (a,i) =>
    (!map || i % 2 == 1) && (a.ty.runtime || a.ty.packed || a.isDyn))
  let mut key := Ty.hole
  let mut openKey := false
  let mut elem := Ty.hole
  for (a,i) in args.zipIdx do
    if map && i % 2 == 0 then
      -- A provisional iterator domain cannot determine a sibling's
      -- storage. Still compare every pair of statically known keys.
      if a.dynamicKey batch && (!a.ty.key || multiple) then
        openKey := true
      else
        unless a.ty.key || (a.ty matches .hole ..) do throw s!"invalid map key {a.ty}"
        key ← key.unify a.ty.promoted
        -- Still check all known keys against one another before choosing
        -- the common runtime carrier for a descriptor-free field.
        if multiple && a.fromField then openKey := true
    else
      -- A provisional key type or a field hint ([] or [*]) can hide
      -- a different runtime domain, including null. Preserve the tag
      -- in dynamic literals and check typed Boolean elements separately.
      let t := if allowTags && (a.ty == .unknown || ((a.sparse || a.fromField) && a.ty.scalar)) then
          Ty.tagged else a.ty.promoted
      elem ← elem.unify t allowTags
  return if map then .map (if openKey then .operand else key) elem else .seq elem

-- A descriptor-free receiver keeps its open field paths. Only a scalar
-- admitted for runtime dispatch needs a placeholder for its unvisited body.
private def itemType (x : Checked) : Ty :=
  match x.ty with
  | .unknown | .seq .. | .map .. | .hinted .. => x.ty.iterator
  | _ => .operand

private def iterationType (op : String) (x : Checked) (ys : List Checked) : Except String Ty := do
  let some last := ys.getLast? | throw "missing body"
  if op != "map" || ys.length == 2 then (ys.headD last).ty.require .bool
  -- No expression for an empty transform's body reaches the printer.
  -- A live consumer can still fix its element type through the new hole.
  return if op == "map" then
      .seq (if x.source.emptyCollection && !last.ty.resolved false then .hole else last.ty.promoted)
    else if op == "filter" then .seq (itemType x) else .bool

private structure Env where
  ctx : Context
  scope : List (String × Checked) := []

-- Carry the uncertainty through operations that return their operands.
-- Indexing a [*] field, unlike iterating over it, returns a known value.
-- Conversions, predicates and size all have their own fixed result type.
private def sparseResult (op : String) (xs : List Checked) (batch : Bool) : Bool :=
  match op, xs with
  | "dyn", [x] => x.lateBound batch || (batch && (x.ty matches .msg ..))
  | "-_", [x] => x.lateBound batch
  | "_[_]", [x,_] => x.sparse && !(x.ty matches .hinted ..)
  | "_?_:_", [_,a,b] => a.sparse || b.sparse
  | _, _ => isArithmetic op && xs.any fun x => x.sparseItems || (batch && (x.isDyn || x.ty == .unknown))

-- Preserve actual storage through overload selection, including chained
-- arithmetic and computed map keys. Predicates and conversions have fixed results.
private def carriesField (op : String) (xs : List Checked) : Bool :=
  match op, xs with
  | "dyn", [x] | "-_", [x] | "_[_]", [x,_] => x.fromField
  | "_?_:_", [_,x,y] => x.fromField || y.fromField
  | _, _ => isArithmetic op && xs.any (·.fromField)

-- A synthetic root can only be substituted at a direct field selection.
-- dyn preserves this use. Indexing and conditionals break the path.
private inductive Use where | value | selection | receiver | key | nullable

-- A comparison may compute null on either side. Permit a mixed nullable
-- branch only along a path that the comparison will actually inspect.
private def argumentUse (use : Use) (op : String) (i : Nat) : Use :=
  if op == "_==_" || op == "_!=_" then .nullable
  else if op == "_?_:_" && i > 0 then (if use matches .selection then .receiver else use)
  else if op == "dyn" then use
  else if op == "_[_]" && i == 0 then .receiver
  else .value

-- Null tests can discard a computed value while keeping its guards. Check
-- the entire operand before that happens, using the solved types on both
-- sides. A direct unknown such as standalone `this != null` is still read.
private def checkNulls (strict : Bool) (use : Use) : Checked → Except String Unit
  | .node e ty args .. => do
    let op := match e with | .call name .. => name | _ => ""
    let equality := op == "_==_" || op == "_!=_"
    if strict then
      if (equality || (op == "dyn" && !(use matches .key))) && args.any (!·.ty.resolved) then
        throw "unresolved null comparison operand"
      if !ty.resolved && (use matches .value) then
        throw "unresolved operand in null comparison"
    let inner := strict || (equality && args.any (·.ty == .null))
    let children := args.map fun x childUse => checkNulls inner childUse x
    for (child,i) in children.zipIdx do
      -- A guarded key is read even when the whole map is discarded.
      if (e matches .map ..) && i % 2 == 0 then child .key
      else child (if e matches .select .. then .selection else argumentUse use op i)

-- Dynamic batch literals can hold tagged scalars. Pass that context
-- through literal containers and dyn independently of nullability.
private def infer (env : Env) (use : Use) (mixed : Bool) : Nat → Expr → Except String Checked
  | 0, _ => throw "insufficient source depth"
  | fuel+1, e => do
    let check := infer env .value false fuel
    match e with
    | .literal v => return .node e (.literal v) []
    | .ident n =>
      if let some x := env.scope.lookup n then
        -- Evidence about a map key cannot erase the independent [*]
        -- field path used when this same receiver is a sequence.
        let t := match use, x.ty with
          | .selection, .hinted v .. => v.enumView
          | _, _ => itemType x
        -- Only a declared numeric iterator has known storage bounds.
        let direct := x.direct && !(x.sparseItems && (t.numeric || t == .operand))
        return .node e t [] none direct (x.sparseItems || t == .operand) x.fromField
      if n == "this" then
        if env.ctx.qualifiedOnly && !(use matches .selection) then
          throw "this requires a field selection"
        return .node e env.ctx.root [] none true
      if n == "now" || n == ".now" then
        unless env.ctx.clock && n == "now" do throw "now requires an explicit evaluation clock"
        return .node e .timestamp []
      if env.ctx.closed then throw s!"free identifier {n}"
      return .node e .unknown []
    | .select recv key _ =>
      let x ← infer env .selection false fuel recv
      let f ← readField env.ctx x key
      let sparse := x.sparse && ((use matches .selection) || (x.ty matches .map ..) ||
        (f.ty matches .path .. | .hinted .. | .unknown))
      return .node e f.ty [x] (some f) x.direct sparse (env.ctx.batch && !f.protobuf)
    | .list es =>
      let xs ← es.mapM (infer env .value mixed fuel)
      return .node e (← literalType false xs env.ctx.batch mixed) xs
        (sparse := xs.any (·.sparse)) (fromField := xs.any (·.fromField))
    | .map pairs =>
      let xs ← (pairs.flatMap fun (k,v) => [k,v]).mapM (infer env .value mixed fuel)
      let t ← literalType true xs env.ctx.batch mixed
      return .node e t xs (sparse := xs.any (·.sparse)) (fromField := xs.any (·.fromField))
    | .call "has" none [arg] =>
      unless arg matches .select .. do throw "has requires a field selection"
      let x ← check arg
      return .node e .bool [x]
    | .call op receiver args =>
      checkStyle op receiver.isSome
      -- Standalone extensions outside the source certificate vocabulary.
      if !env.ctx.batch && ["isFinite","trim","lowerAscii"].contains op then
        throw s!"unsupported CEL call {op}"
      if let some recv := receiver then
        if comprehension op then
          let .ident binder :: bodies := args | throw s!"{op} requires a binder"
          unless bodies.length == 1 || (op == "map" && bodies.length == 2) do
            throw s!"invalid {op} arity"
          let x ← check recv
          unless (x.ty matches .seq .. | .hinted .. | .map .. | .unknown) ||
              (env.ctx.batch && (x.isDyn || x.sparse)) do
            throw s!"{op} requires a collection"
          let quantified := op == "all" || op == "exists"
          if !quantified && (x.ty matches .map ..) && !recv.emptyCollection && !env.ctx.batch then
            throw s!"unsupported ordered map operation {op}"
          let inner := {env with scope := (binder,x) :: env.scope}
          let ys ← bodies.mapM (infer inner .value false fuel)
          let sparse := if op == "filter" then x.sparseItems
            else op == "map" && ys.getLast?.any (·.sparse)
          let fromField := if op == "filter" then x.fromField
            else op == "map" && ys.getLast?.any (·.fromField)
          return .node e (← iterationType op x ys) (x :: ys) (sparse := sparse) (fromField := fromField)
      let allowMixed := env.ctx.batch && mixedArguments op args
      let xs ← (receiver.toList ++ args).mapIdxM fun i arg =>
        infer env (argumentUse use op i) allowMixed fuel arg
      let t ← checkCall op xs (use matches .nullable) (batch := env.ctx.batch)
      let direct := (op == "_[_]" || op == "dyn") && xs.head?.any (·.direct)
      let projection := env.ctx.batch && op == "dyn" && (use matches .selection)
      return .node e t xs none direct (projection || sparseResult op xs env.ctx.batch) (carriesField op xs)

/-- The receiver of a comprehension lies outside its binding scope. -/
public def binder? : Expr → Option String
  | .call op (some _) (.ident key :: _) => if comprehension op then some key else none
  | _ => none

-- A batch [*] hint describes indexed values, not necessarily the keys
-- visited by a comprehension. Gather evidence by descriptor path, before
-- checking either side of a conjunction. A filter retains the same items.
private structure Origin where
  ty : Ty := .unknown
  -- Siblings can carry independently bound iterators. Keep each path
  -- with its own possible sequence element until an outside use fixes it.
  iterated : List (String × Ty) := []
  -- Keep the two projections separate when a key is wrapped in a
  -- literal or a transformation and later read back.
  key? : Option Origin := none
  value? : Option Origin := none
  deriving Inhabited

private abbrev Domains := List (String × Ty)

private structure KeyHints where
  required : Domains := []
  suggested : Domains := []
  deferred : Domains := []
  /-- Disjoint classes of iterators sharing one promoted literal carrier. -/
  siblings : List (List String) := []

private def KeyHints.link (s : KeyHints) (paths : List String) : KeyHints :=
  let (same,rest) := s.siblings.partition (·.any paths.contains)
  {s with siblings := (paths ++ same.flatten).eraseDups :: rest}

private def KeyHints.spread (s : KeyHints) (ds : Domains) : Domains :=
  ds.flatMap fun (p,t) =>
    let paths := (s.siblings.find? (·.contains p)).getD [p]
    paths.map (·,t)

private def requireKey (path : String) (ty : Ty) : StateM KeyHints Unit :=
  modify fun s => {s with required := (path,ty)::s.required}

private def Origin.defer (a : Origin) : StateM KeyHints Unit := do
  for (path,_) in a.iterated do
    modify fun s => {s with deferred := (path,.operand)::s.deferred}

private def Origin.item (a : Origin) (known : Domains) : Origin :=
  match a.ty with
  | .hinted _ path _ =>
    if let some k := known.lookup path then {ty := k}
    else {ty := a.ty.iterator, iterated := [(path,a.ty.iterator)]}
  | .map k _ => a.key?.getD {ty := k}
  | _ => a.value?.getD {ty := a.ty.iterator}

-- Comparing two iterators gives no independent key evidence. Preserve
-- that distinction through list and map literals.
private def Origin.evidence : Origin → Ty
  | ⟨_,_::_,_,_⟩ => .unknown
  | ⟨.seq _ l,_,_,some v⟩ => .seq v.evidence l
  | ⟨.map ..,_,some k,some v⟩ => .map k.evidence v.evidence
  | a => a.ty

private def Origin.expect (a : Origin) (k : Ty) (sameDomain := false) : StateM KeyHints Unit := do
  match k with
  | .seq t _ | .hinted t .. =>
    if let some val := a.value? then val.expect t sameDomain
  | .map key t =>
    if let some i := a.key? then i.expect key sameDomain
    if let some val := a.value? then val.expect t sameDomain
  | _ => pure ()
  for (path,v) in a.iterated do
    if k.numeric then
      -- Arithmetic and homogeneous siblings fix a domain. Comparisons
      -- only suggest one. A double can compare with an integer key
      -- without becoming a storage type.
      if sameDomain then
        if k.integral || v.wide == k.wide then requireKey path k.wide
      else if k.integral || !v.numeric then
        if let .ok domain := keyCarrier k.wide then
          modify fun s => {s with suggested := (path,domain)::s.suggested}
    else if k.key then requireKey path k
termination_by structural k

-- Reconcile corresponding leaves through nested literal shapes. Siblings
-- share one promoted carrier, whereas equality allows mixed numeric types.
private def Origin.merge (a b : Origin) (sameDomain := true) : StateM KeyHints Origin := do
  match a,b with
  | ⟨.seq ..,[],_,some x⟩, ⟨.seq ..,[],_,some y⟩ =>
    let v ← x.merge y sameDomain
    return {ty := .seq v.ty, value? := some v}
  | ⟨.map ..,[],some i,some x⟩, ⟨.map ..,[],some j,some y⟩ =>
    let k ← i.merge j sameDomain
    let v ← x.merge y sameDomain
    return {ty := .map k.ty v.ty, key? := some k, value? := some v}
  | _,_ =>
    if a.ty == .unknown || a.ty == .hole then return b
    if b.ty == .unknown || b.ty == .hole then return a
    a.expect b.evidence sameDomain
    b.expect a.evidence sameDomain
    if a.iterated.isEmpty then return a
    if b.iterated.isEmpty then return b
    let paths := (a.iterated ++ b.iterated).eraseDups
    if sameDomain then modify (·.link (paths.map Prod.fst))
    let t := (a.ty.promoted.unify b.ty.promoted).toOption
    let joined := {ty := t.getD .operand, iterated := paths : Origin}
    if t.isNone && (sameDomain || !compatible a.ty b.ty) then joined.defer
    return joined
termination_by structural a

private def siblings (xs : List Origin) (mixed : Bool) : StateM KeyHints Origin := do
  -- A tagged sibling supplies no storage evidence for a different
  -- element. In particular it cannot constrain the key of an outer map.
  if mixed && xs.length > 1 then return {ty := .tagged}
  xs.foldlM (fun a b => a.merge b) {ty := .hole}

private def keyHints (ctx : Context) (source : Expr) (known : Domains) : KeyHints :=
  let visit : List (String × Origin) → Bool → StateM KeyHints Origin := fold (fun e children scope mixed => do
    if let some v := binder? e then
      let recv::_::bodies := children | return {}
      let a ← recv scope false
      let item := a.item known
      let ys ← bodies.mapM (· ((v,item)::scope) false)
      if !(e matches .call "map" ..) || ys.length == 2 then
        if let some pred := ys.head? then pred.expect .bool true
      if e matches .call "filter" .. then return {ty := .seq item.ty, value? := some item}
      if e matches .call "map" .. then
        let y := ys.getLastD {}
        return {ty := .seq y.ty.promoted, value? := some {y with ty := y.ty.promoted}}
      return {ty := .bool}
    let inner := match e with
      | .call op _ args => mixedArguments op args
      | .list .. | .map .. => mixed
      | _ => false
    let args ← children.mapM (· scope inner)
    match e,args with
    | .ident v,_ => return (scope.lookup v).getD {}
    | .literal v,_ => return {ty := .literal v}
    | .list es,_ =>
      let v ← siblings args (mixed || es.any (· matches .call "dyn" ..))
      return {ty := .seq v.ty.promoted, value? := some v}
    | .map es,_ =>
      let (keys,values) := args.zipIdx.partition fun (_,i) => i % 2 == 0
      let k ← siblings (keys.map Prod.fst) (mixed || es.any (·.1 matches .call "dyn" ..))
      let v ← siblings (values.map Prod.fst) (mixed || es.any (·.2 matches .call "dyn" ..))
      return {ty := .map k.ty.promoted v.ty.promoted, key? := some k, value? := some v}
    | .select _ name _,[x] =>
      if let .hinted _ p _ := x.ty then requireKey p .string
      if let some key := x.key? then key.expect .string true
      if let some v := x.value? then return v
      return {ty := ((selectField ctx x.ty name).toOption.map (·.ty)).getD .unknown}
    | .call "dyn" ..,[x] => return x
    | .call "_[_]" _ [target,key],[x,i] =>
      -- A dynamic key can miss a map of another domain. Such a search
      -- constrains neither the stored key nor the operand's source.
      unless dynamicSearch key target do
        match x.ty with
        | .hinted _ p _ =>
          if i.evidence == .string || i.evidence == .bool then requireKey p i.ty
        | .map .. =>
          let stored := x.item known
          i.expect stored.evidence
          stored.expect i.evidence
        | .seq .. => i.expect .i64
        | _ => pure ()
      return x.value?.getD {ty := x.ty.element}
    | .call "@in" _ [key,target],[x,y] =>
      unless dynamicSearch key target do
        let item := y.item known
        x.expect item.evidence
        item.expect x.evidence
      return {ty := .bool}
    | .call op recv es,x::xs =>
      let y := xs.headD {}
      if op == "_&&_" || op == "_||_" then
        x.expect .bool true
        y.expect .bool true
        return {ty := .bool}
      if let ("_?_:_", [a,b]) := (op,xs) then
        x.expect .bool true
        let branch ← a.merge b
        return {branch with ty := branch.ty.promoted}
      let arith := isArithmetic op
      let overload := fun (domain : Option Ty) =>
        let values := (recv.toList ++ es).zipWith (fun src a =>
          let t := if a.iterated == x.iterated then domain.getD a.ty else a.ty
          Checked.node src t [] (sparse := !a.iterated.isEmpty && domain.isNone)) args
        (checkCall op values false).toOption
      let candidate := overload none
      -- Explicit dynamic dispatch can fail and have its error absorbed.
      -- Its operands neither constrain each other nor transmit key evidence
      -- from an enclosing comparison back into their independent domains.
      if arith && es.any dynamicValue then return {ty := candidate.getD .operand}
      -- Unary minus requires signed or floating arithmetic even when a
      -- heterogeneous comparison mentions an unsigned literal first.
      if op == "-_" && !x.iterated.isEmpty then
        let domain := if x.ty.wide == .f64 then Ty.f64 else Ty.i64
        x.expect domain true
        return {x with ty := domain}
      -- With only ambiguous operands we cannot reject an overload based
      -- on an indexed value. Keep the operation polymorphic until Lean
      -- resolves it. An enclosing use can still supply a concrete domain.
      if !x.iterated.isEmpty && !y.iterated.isEmpty && (arith || isComparison op) then
        if candidate.isNone then args.forM Origin.defer
        if isComparison op then return {ty := .bool}
        let paths := (x.iterated ++ y.iterated).eraseDups
        modify (·.link (paths.map Prod.fst))
        return {ty := candidate.getD .operand, iterated := paths}
      if isComparison op && !es.any dynamicValue then discard <| x.merge y false
      if arith then
        x.expect y.evidence true
        y.expect x.evidence true
      if op == "contains" && x.iterated.isEmpty && (x.ty matches .seq .. | .hinted ..) &&
          !recv.any dynamicValue && !es.any dynamicValue then
        let item := x.item known
        y.expect (if x.ty matches .seq .. then item.evidence else x.ty.element)
        if x.ty matches .seq .. then item.expect y.evidence
      -- Member signatures constrain argument positions as well as the
      -- receiver. A single isIpPrefix argument retains both overloads.
      match op,xs with
      | "isIp", [v] | "isInf", [v] => v.expect .i64 true
      | "isHostAndPort", [b] => b.expect .bool true
      | "isIpPrefix", [v,b] => v.expect .i64 true; b.expect .bool true
      | "contains", [p] | "startsWith", [p] | "endsWith", [p] =>
        if x.evidence == .string then p.expect .string true
      | _,_ => pure ()
      -- Check the receiver overloads even if the provisional projection
      -- happened to fit. A unique domain outranks heterogeneous comparisons.
      if !x.iterated.isEmpty && (recv.isSome || op == "matches" || op == "size" || op == "!_") then
        let choices := [Ty.string,.bool,.bytes,.f64].filterMap fun k =>
          (overload (some k)).map (k,·)
        if let [(k,t)] := choices then
          if !(x.ty matches .seq .. | .hinted ..) || candidate.isNone then
            x.expect k true
            return {ty := t}
        if candidate.isNone && choices.any (·.1 == .string) then x.expect .string true
      if let some t := candidate then return {ty := t}
      return {}
    | _,_ => return {}) source
  let hints := ((visit [("this",{ty := ctx.root})] false).run {}).2
  -- Comparisons may mention both signs in either order. Choose a stable
  -- checking domain for the whole class. Lean supplies the real width.
  let (signed,other) := (hints.spread hints.suggested).partition (·.2 == .i64)
  {hints with
    required := hints.spread hints.required
    suggested := signed ++ other
    deferred := hints.spread hints.deferred}

private def Ty.withKeys (keys : Domains) : Ty → Ty
  | .hinted t p prev =>
    let value := t.withKeys keys
    -- Path identity matters only while collecting evidence. Two fields
    -- with identical final carriers can subsequently be compared.
    let k := (keys.lookup p).getD prev
    -- A method or a sibling can require a string or Boolean without
    -- proving the runtime key has that type. Only a declared key removes
    -- the need to check the operand when its value is discarded.
    if k == value.wide then .sparse value else .hinted value "" k
  -- External storage need not itself be a legal literal key. Resolve
  -- it via MapKeyValid before it can constrain a sibling such as {}.
  | .map k t => .map (if k.nativeKey then k else .operand) (t.withKeys keys)
  | .option t => .option (t.withKeys keys)
  | .seq t l => .seq (t.withKeys keys) l
  | t => t

private def batchKeys (ctx : Context) (source : Expr) : Except String Context := do
  -- An independent use of i can constrain j through [i,j], even when
  -- the use follows the literal. Only propagate required domains. Each
  -- pass fixes at least one more path, bounded by the number of nodes.
  let mut known := []
  let mut hints := keyHints ctx source known
  if !hints.required.isEmpty then
    for _ in [:fold (fun _ ns => ns.sum + 1) source] do
      let more := hints.required.filter fun (p,_) => (known.lookup p).isNone
      if more.isEmpty then break
      known := more ++ known
      hints := keyHints ctx source known
  let keys := known ++ hints.required ++ hints.suggested ++ hints.deferred
  for (path,k) in keys do
    if k == .operand then continue
    if let some other := keys.lookup path then
      unless compatible k other do throw s!"incompatible key types for {path}: {k} and {other}"
  return {ctx with root := ctx.root.withKeys keys, field := fun p k => do
    let f ← ctx.field p k
    return {f with ty := f.ty.withKeys keys}}

-- Number the unknown positions of empty literals. Structural equations
-- tie an iterator to its receiver and every sibling to the same result
-- carrier. Comparisons only supply hints after these links are in place.
private structure Slot where
  type : Ty
  key : Bool
  ordered : Bool
  deriving Inhabited

private structure Inference where
  slots : Array Slot := #[]
  traversals : Array (Ty × Ty) := #[]
  direct : Array (Ty × Ty) := #[]
  contextual : Array (Ty × Ty) := #[]
  fallback : Array (Ty × Ty) := #[]

private abbrev Solve := StateT Inference (Except String)

private def Ty.holesM [Monad m] (f : Nat → Bool → m Ty) (key := false) : Ty → m Ty
  | .hole i => f i key
  | .seq t l => return .seq (← holesM f false t) l
  | .map k t => return .map (← holesM f true k) (← holesM f false t)
  | t => pure t

private def freshSlot (ordered : Bool) (_ : Nat) (key : Bool) : Solve Ty := do
  let t := Ty.hole (← get).slots.size
  modify fun s => {s with slots := s.slots.push ⟨t,key,ordered⟩}
  return t

-- Retain the collection shape of an opposite operand without using null
-- as evidence for storage. Each such leaf remains independently solvable.
private def Ty.shape : Ty → Solve Ty
  | .null => freshSlot false 0 false
  | .seq t l => return .seq (← t.shape) l
  | .map k v => return .map k (← v.shape)
  | t => return t

private def assign (weak : Bool) (i : Nat) (t : Ty) : Solve Unit := do
  let slot := (← get).slots[i]!
  if let .hole j := t then
    modify fun s => {s with slots := s.slots.modify j fun v =>
      {v with key := slot.key || v.key, ordered := slot.ordered || v.ordered}}
  else if t != .unknown then
    -- An unvisited body can suggest a carrier, never override a live use.
    if slot.ordered && !t.ordered then
      if weak then return
      throw s!"unordered type {t}"
    if weak && slot.key && !(t.key || t.numeric) then return
  let ty ← if slot.key then keyCarrier t else pure t
  modify fun s => {s with slots := s.slots.set! i {slot with type := ty}}

-- A comparison can relate different numeric widths. Only unknown
-- positions are linked. Concrete carriers passed the overload check.
private def align (bind : Nat → Ty → Solve Unit) : Ty → Ty → Solve Unit
  | .hole i,t | t,.hole i => bind i t
  | .seq x _,.seq y _ => align bind x y
  | .map k x,.map l y => do align bind k l; align bind x y
  -- A [*] hint determines the indexed value. Leave an empty map's
  -- unknown key to the opposite Lean map, including under other literals.
  | .hinted x ..,.map k y | .map k x,.hinted y .. => do
    if let .hole i := k then bind i .unknown
    match x,y with
    | .hole i,t | t,.hole i => bind i t.promoted
    | _,_ => align bind x y
  | .unknown,t | t,.unknown => do
    discard <| t.holesM fun i _ => do bind i .unknown; return .unknown
  | _,_ => pure ()
termination_by structural a _ => a

private def bindSlot (weak : Bool) : Nat → Nat → Ty → Solve Unit
  | 0,_,_ => throw "cyclic collection type constraints"
  | n+1,i,t => do
    let slots := (← get).slots
    let a := slots[i]!.type
    if a == t then return
    if a != .hole i then return ← align (bindSlot weak n) a t
    if let .hole j := t then
      if slots[j]!.type != t then return ← bindSlot weak n i slots[j]!.type
      -- Parents are numbered before their children. Share their slot
      -- directly instead of chaining successive siblings together.
      if i < j then return ← assign weak j (.hole i)
    assign weak i t

-- Each side can follow at most one substitution per slot.
private def link (a b : Ty) (weak := false) : Solve Unit := do
  unless a == b do align (bindSlot weak ((← get).slots.size * 2 + 1)) a b

private def hint (live : Bool) (a b : Ty) (direct := false) : Solve Unit := do
  let a ← a.shape
  let b ← b.shape
  modify fun s =>
    if !live then {s with fallback := s.fallback.push (a,b)}
    else if direct then {s with direct := s.direct.push (a,b)}
    else {s with contextual := s.contextual.push (a,b)}

private def constrain (batch : Bool) (scope : List (String × Ty)) (live order : Bool) : Checked → Solve Checked
  | .node e raw xs field direct sparse fromField => do
    let t ← raw.holesM (freshSlot order)
    -- Even a structural constraint inside an unvisited body (e.g. [i, "x"])
    -- must wait for all uses of the actual result to supply their carriers.
    let connect := fun a b => if live then link a b else hint false a b
    let ordered := match e with
      | .call op none _ => live && isOrder op
      | _ => false
    let children := xs.map fun x env active => constrain batch env active ordered x
    let args ← match binder? e, children with
      | some key, recv::bodies => do
        let a ← recv scope live
        let inner := (key,itemType a)::scope
        pure (a :: (← bodies.mapM (· inner (live && !a.source.emptyCollection))))
      | _,_ => children.mapM (· scope live)
    match e,args with
    -- A bound variable always shares its slot with the iterator, even
    -- in a body whose comparison hints have been deferred.
    | .ident name,_ => if let some ty := scope.lookup name then link t ty
    | .list ..,_ => for x in args do connect t.element x.ty.promoted
    | .map ..,_ => for (x,i) in args.zipIdx do
        connect (if i % 2 == 0 then t.iterator else t.element) x.ty.promoted
    | .select ..,[a] => if a.ty matches .map .. then connect a.ty (.map .string t)
    | .call "dyn" ..,[a] => link t a.ty
    | .call "_+_" ..,[a,b] =>
      connect t (a.ty.asSequence b.ty).promoted
      connect t (b.ty.asSequence a.ty).promoted
    | .call "_?_:_" ..,[_,a,b] =>
      -- An indexed empty collection can leave the entire arm open,
      -- even when the other arm fixes the result to a scalar.
      if a.ty != .null then connect t a.ty.promoted
      if b.ty != .null then connect t b.ty.promoted
    | .call "_[_]" ..,[a,k] =>
      connect t a.ty.element
      if (a.ty matches .map ..) && !runtimeQuery batch k a then hint live a.ty.iterator k.ty.promoted
    | .call "@in" ..,[x,a] | .call "contains" (some _) _,[a,x] =>
      let elem := if e matches .call "@in" .. then a.ty.memberType x.ty else a.ty.element.compared x.ty
      unless (x.sparse && a.empty) || ((a.ty matches .map ..) && runtimeQuery batch x a) do
        hint live elem.promoted (x.ty.compared elem).promoted
    | .call op none _,[a,b] =>
      -- Comparing with null tests a value without constraining its storage.
      if isComparison op && a.ty != .null && b.ty != .null then
        hint live (a.ty.compared b.ty).promoted (b.ty.compared a.ty).promoted
          ((variable? a.source).isSome || (variable? b.source).isSome)
    | .call op (some _) ..,a::ys =>
      if op == "filter" || op == "map" then
        let elem := if op == "filter" then itemType a else (ys.getLastD a).ty.promoted
        -- Empty traversals copy no items. Reconcile their live result
        -- types first, before taking any hints from the erased body.
        if live && a.source.emptyCollection then
          modify fun s => {s with traversals := s.traversals.push (t.element,elem)}
        else connect t.element elem
    | _,_ => pure ()
    return .node e t args field direct sparse fromField

-- An order constraint restricts the possible domain but supplies no type.
-- Only choose storage defaults after checking standalone key evidence.
private def resolve (slots : Array Slot) (deferred : Ty) (defaults : Bool) : Nat → Nat → Bool → Except String Ty
  | 0,_,_ => throw "cyclic collection type constraints"
  | n+1,i,_ => do
    let slot := slots[i]!
    let t := slot.type
    if t == .hole i then
      if !defaults then return .unknown
      return if slot.ordered then .i64 else .bool
    -- Descriptor-free expressions may defer the literal type to Lean.
    if t == .unknown then return deferred
    t.holesM (resolve slots deferred defaults n)

-- Reapply the same overloads to the solved operands. A checked expression
-- can occur in several independent constraints before its holes are filled.
private def recheck (ctx : Context) (use : Use) (e : Expr) (ty : Ty) (args : List Checked) : Except String Unit := do
  let actual ← match e,args with
    | .list ..,_::_ => literalType false args ctx.batch ty.element.packed
    | .map ..,_::_ => literalType true args ctx.batch ty.element.packed
    | .select _ key _,[a] => do pure (← readField ctx a key).ty
    | .call "has" ..,_ => pure Ty.bool
    | .call op (some _) _,a::ys =>
      if comprehension op then
        if a.source.emptyCollection then pure ty else iterationType op a ys
      else checkCall op args false true ctx.batch
    | .call op none _,_ => checkCall op args (use matches .nullable) true ctx.batch
    | _,_ => pure ty
  unless actual == ty do throw s!"inconsistent result carrier {ty}, expected {actual}"

private def specialize (ctx : Context) (slots : Array Slot) (live : Bool) (use : Use) : Checked → Except String Checked
  | .node e t xs field direct sparse fromField => do
    -- Defaulting the storage of an empty container cannot establish
    -- that a computed key in a nonempty standalone literal is legal.
    if !ctx.batch && !ctx.closed && (e matches .map (_::_)) then
      if let .hole i := t.iterator then
        unless (← resolve slots .unknown false slots.size i true).key do
          throw "invalid map key unknown"
    let ty ← t.holesM (resolve slots .hole true slots.size)
    let empty := (binder? e).isSome && xs.head?.any (·.source.emptyCollection)
    let children := xs.map fun a active subUse => specialize ctx slots active subUse a
    let args ← children.mapIdxM fun i child => do
      let subUse := match e with
        | .call op .. => argumentUse use op i
        | _ => .value
      child (live && (i == 0 || !empty)) subUse
    if live then recheck ctx use e ty args
    return .node e ty args (field.map fun f => {f with ty}) direct sparse fromField

private def solve (ctx : Context) (tree : Checked) : Except String Checked := do
  let (indexed,s) ← (constrain ctx.batch [] true false tree).run {}
  if s.slots.isEmpty then return tree
  let (_,s) ← (do
    for (a,b) in s.direct ++ s.contextual do link a b
    for (a,b) in s.traversals ++ s.fallback do
      -- An iterator may have acquired an opaque field type through another
      -- slot. Only a live operand can supply such a type to Lean.
      let slots := (← get).slots
      let actual := fun t => Ty.holesM (resolve slots .unknown true slots.size) false t
      if (← actual a).resolved false && (← actual b).resolved false then
        link a b true : Solve Unit).run s
  specialize ctx s.slots true .value indexed

public def check (ctx : Context) (source : Expr) : Except String Checked := do
  let ctx ← if ctx.batch then batchKeys ctx source else pure ctx
  let tree ← solve ctx (← infer {ctx} .value false (depth source) source)
  checkNulls false .value tree
  return tree

public def compile (ctx : Context) (text : String) : Except String Checked := do
  check ctx (← parse text)

end Protovalidate.Codegen.CEL
