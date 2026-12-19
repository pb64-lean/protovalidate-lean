module

public import Protovalidate.Cel.SourceSyntax
public import Protovalidate.Cel.SourcePrimitives
public import Protovalidate.Cel.Boolean

@[expose] public section

namespace Cel.Source

def Environment.forValue (native : Primitives.Native) (value : Value) : Environment :=
  fun name => if name = "this" then some value
    else if name = "now" then some (.timestamp native.now) else none

def booleanResult : Result → Cel.Semantics.BooleanResult
  | .ok (.boolean value) => .value value
  | _ => .error

def fromBoolean : Cel.Semantics.BooleanResult → Result
  | .value value => .ok (.boolean value)
  | .error => .error .typeMismatch

def booleanValue : Result → Except Fault Bool
  | .ok (.boolean value) => .ok value
  | .error error => .error error
  | _ => .error .typeMismatch

def elements : Value → Except Fault (List Value)
  | .list values => .ok values
  | .map entries => .ok (entries.map (·.1))
  | _ => .error .typeMismatch

def keyEqual (native : Primitives.Native) (left right : Value) : Except Fault Bool :=
  booleanValue (Primitives.apply native .equal [left, right])

def mapLookup (native : Primitives.Native) (key : Value) : List (Value × Value) → Result
  | [] => .error .missingValue
  | (candidate, value) :: rest => do
      if ← keyEqual native key candidate then pure value else mapLookup native key rest

/-- CEL map construction overwrites an earlier equal key. Iteration order is
not an observation law; the original map operations are interpreted by keys. -/
def mapInsert (native : Primitives.Native) (key value : Value)
    (entries : List (Value × Value)) : Except Fault (List (Value × Value)) := do
  let rest ← entries.filterM fun entry => return !(← keyEqual native key entry.1)
  pure ((key, value) :: rest)

/-- Map lookup converts dynamic doubles before comparing keys. Using
mixed numeric equality here could round an integer key above 2^53. -/
def mapIndex (native : Primitives.Native) (key : Value) (entries : List (Value × Value)) : Result :=
  match key with
  | .double bits =>
    match Cel.Numeric.doubleKey? bits with
    | some (.inl i) => mapLookup native (.signed i.toInt) entries
    | some (.inr u) => mapLookup native (.unsigned u.toNat) entries
    | none => .error .missingValue
  | _ => mapLookup native key entries

def index (native : Primitives.Native) (receiver position : Value) : Result :=
  match receiver, position with
  | .list values, .signed position =>
      if position < 0 then .error .missingValue
      else toExcept (values[position.toNat]?) .missingValue
  | .list values, .unsigned position =>
      toExcept (Cel.Numeric.lookup? values (.unsigned position)) .missingValue
  | .list values, .double bits =>
      toExcept (Cel.Numeric.lookup? values (.double bits)) .missingValue
  | .map entries, key => mapIndex native key entries
  | _, _ => .error .typeMismatch

/-- A map search observes the success of indexing. Only a missing key
counts as false. A sequence instead compares each element to the item. -/
def membership (native : Primitives.Native) (item receiver : Value) : Result :=
  match receiver with
  | .map entries =>
    match mapIndex native item entries with
    | .ok _ => .ok (.boolean true)
    | .error .missingValue => .ok (.boolean false)
    | .error e => .error e
  | .list values => do return .boolean (← values.anyM (keyEqual native item))
  | _ => .error .typeMismatch

def select (native : Primitives.Native) (receiver : Value) (name : String)
    (testOnly : Bool) : Result :=
  match receiver with
  | .defaultObject typeName =>
      match native.defaultField typeName name with
      | some (present, value) => .ok (if testOnly then .boolean present else value)
      | none => .error .missingValue
  | .object _ _ =>
      match receiver.field? name with
      | some (present, value) => .ok (if testOnly then .boolean present else value)
      | none => .error .missingValue
  | .map entries =>
      if testOnly then membership native (.string name) receiver
      else mapLookup native (.string name) entries
  | _ => .error .typeMismatch

def primitive? : String → Option Primitive
  | "_+_" => some .add | "_-_" => some .sub | "_*_" => some .mul
  | "_/_" => some .div | "_%_" => some .mod | "-_" => some .neg
  | "_==_" => some .equal | "_<_" => some .less | "_<=_" => some .lessEqual
  | "_>_" => some .greater | "_>=_" => some .greaterEqual
  | "size" => some .size | "contains" => some .contains
  | "startsWith" => some .startsWith | "endsWith" => some .endsWith
  | "matches" => some .matches
  | "int" => some .toInt | "uint" => some .toUInt | "double" => some .toDouble
  | "bool" => some .toBool | "string" => some .toString | "bytes" => some .toBytes
  | "timestamp" => some .timestamp | "duration" => some .duration
  | "isNan" => some .isNan | "isInf" => some .isInf
  | "isEmail" => some .isEmail | "isHostname" => some .isHostname
  | "isUri" => some .isUri | "isUriRef" => some .isUriRef
  | "isIp" => some .isIp | "isIpPrefix" => some .isIpPrefix
  | "isHostAndPort" => some .isHostAndPort | "unique" => some .unique
  | _ => none

/-- Independent evaluation of original CEL nodes. Fuel decreases only through
the finite syntax tree, never through collection length. Successful source
certificates use the reflected tree's structural depth. False/true absorption
is evaluated before an unabsorbed Boolean error is reported. -/
def eval (native : Primitives.Native) (fuel : Nat) (environment : Environment)
    (expression : Expr) : Result :=
  match fuel with
  | 0 => .error .exhausted
  | fuel + 1 =>
    let evaluate := eval native fuel environment
    match expression with
    | .literal value => .ok value.value
    | .ident name => toExcept (environment name) .missingValue
    | .select operand field testOnly => do select native (← evaluate operand) field testOnly
    | .list values => return .list (← values.mapM evaluate)
    | .map entries => do
        let pairs ← entries.mapM fun (key, value) => do pure (← evaluate key, ← evaluate value)
        let values ← pairs.foldlM (init := []) fun entries (key, value) =>
          mapInsert native key value entries
        pure (.map values)
    | .call function receiver arguments =>
      match primitive? function with
      | some operation => do
          let args ← match receiver with
            | none => arguments.mapM evaluate
            | some receiver => do pure ((← evaluate receiver) :: (← arguments.mapM evaluate))
          Primitives.apply native operation args
      | none =>
      match function, receiver, arguments with
      | "!_", none, [value] => fromBoolean (booleanResult (evaluate value)).not
      | "_&&_", none, [left, right] =>
          fromBoolean ((booleanResult (evaluate left)).and (booleanResult (evaluate right)))
      | "_||_", none, [left, right] =>
          fromBoolean ((booleanResult (evaluate left)).or (booleanResult (evaluate right)))
      | "_?_:_", none, [condition, left, right] => do
          if ← booleanValue (evaluate condition) then evaluate left else evaluate right
      | "_!=_", none, [left, right] => do
          pure (.boolean (!(← keyEqual native (← evaluate left) (← evaluate right))))
      | "_[_]", none, [receiver, position] => do
          index native (← evaluate receiver) (← evaluate position)
      | "@in", none, [item, receiver] | "_in_", none, [item, receiver] => do
          membership native (← evaluate item) (← evaluate receiver)
      | "has", none, [.select receiver field _] => do
          select native (← evaluate receiver) field true
      | "dyn", none, [value] | "dyn", some value, [] => evaluate value
      | "all", some receiver, [.ident name, body] => do
          let values ← elements (← evaluate receiver)
          fromBoolean (Cel.Semantics.BooleanResult.all (values.map fun value =>
            booleanResult (eval native fuel (environment.bind name value) body)))
      | "exists", some receiver, [.ident name, body] => do
          let values ← elements (← evaluate receiver)
          fromBoolean (Cel.Semantics.BooleanResult.any (values.map fun value =>
            booleanResult (eval native fuel (environment.bind name value) body)))
      | "exists_one", some receiver, [.ident name, body]
      | "existsOne", some receiver, [.ident name, body] => do
          let values ← elements (← evaluate receiver)
          let results ← values.mapM fun value =>
            booleanValue (eval native fuel (environment.bind name value) body)
          pure (.boolean (results.count true == 1))
      | "filter", some receiver, [.ident name, body] => do
          let values ← elements (← evaluate receiver)
          let filtered ← values.filterM fun value =>
            booleanValue (eval native fuel (environment.bind name value) body)
          pure (.list filtered)
      | "map", some receiver, [.ident name, body] => do
          let values ← elements (← evaluate receiver)
          pure (.list (← values.mapM fun value =>
            eval native fuel (environment.bind name value) body))
      | "map", some receiver, [.ident name, predicate, body] => do
          let values ← elements (← evaluate receiver)
          let filtered ← values.filterM fun value =>
            booleanValue (eval native fuel (environment.bind name value) predicate)
          pure (.list (← filtered.mapM fun value =>
            eval native fuel (environment.bind name value) body))
      | _, _, _ => .error .typeMismatch
termination_by structural fuel

end Cel.Source
