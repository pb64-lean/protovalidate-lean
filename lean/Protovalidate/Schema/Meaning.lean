module

public import Protovalidate.Schema.Standard
public import Protovalidate.Schema.Structure
public import Protovalidate.Cel.SourceMeaning

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source

def Primitives.ofCel (native : Cel.Source.Primitives.Native) : Primitives where
  doubleOrder := {
    equal := fun a b => (Cel.Source.Primitives.doubleNumber a).equal (Cel.Source.Primitives.doubleNumber b)
    less := fun a b => match (Cel.Source.Primitives.doubleNumber a).compare (Cel.Source.Primitives.doubleNumber b) with
      | .ok .lt => true | _ => false
    lessEqual := fun a b => match (Cel.Source.Primitives.doubleNumber a).compare (Cel.Source.Primitives.doubleNumber b) with
      | .ok .lt | .ok .eq => true | _ => false
  }
  doubleFinite := fun bits => match Cel.Source.Primitives.doubleNumber bits with
    | .finite _ _ => true | _ => false
  stringPrefix := fun value pattern => value.startsWith pattern
  stringSuffix := fun value pattern => value.endsWith pattern
  stringContains := fun value pattern => pattern.isEmpty || (value.splitOn pattern).length != 1
  regex := native.regex
  format := fun format value => match format with
    | .email => native.email value
    | .hostname => native.hostname value
    | .ip => native.ip value 0
    | .ipv4 => native.ip value 4
    | .ipv6 => native.ip value 6
    | .uri => native.uri value
    | .uriReference => native.uriReference value
    | .address => native.hostname value || native.ip value 0
    | .uuid => native.regex "^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$" value
    | .trimmedUuid => native.regex "^[0-9a-fA-F]{32}$" value
    | .ipWithPrefix => native.ipPrefix value 0 false
    | .ipv4WithPrefix => native.ipPrefix value 4 false
    | .ipv6WithPrefix => native.ipPrefix value 6 false
    | .ipPrefix => native.ipPrefix value 0 true
    | .ipv4Prefix => native.ipPrefix value 4 true
    | .ipv6Prefix => native.ipPrefix value 6 true
    | .hostAndPort => native.hostAndPort value true
  bytesPrefix := fun value pattern => value.take pattern.length == pattern && pattern.length ≤ value.length
  bytesSuffix := fun value pattern => value.drop (value.length - pattern.length) == pattern && pattern.length ≤ value.length
  bytesContains := Cel.Source.Primitives.listContains
  equal := Cel.Source.Primitives.equal native

/-- Both text and its original parsed tree are retained. The parser and direct
serialization are source-observation leaves; no lowered CEL is stored here. -/
structure CelRule where
  original : String
  expression : Expr
  depth : Nat
  deriving Repr

inductive Annotation where
  | standard (rules : Standard)
  | cel (rule : CelRule)
  deriving Repr

def Annotation.Accepts (native : Cel.Source.Primitives.Native) : Annotation → Value → Prop
  | .standard rules, value => rules.Accepts (.ofCel native) value
  | .cel rule, value => Cel.Source.accepts
      (Cel.Source.eval native rule.depth (Environment.forValue native value) rule.expression)

abbrev MessageRules := Rules Annotation

def MessageRules.Accepts (native : Cel.Source.Primitives.Native) (rules : MessageRules) (value : Value) : Prop :=
  Rules.Accepts (Annotation.Accepts native) rules value

end Protovalidate.Schema
