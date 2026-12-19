import Protovalidate.Schema.Meaning

/-- Encode all source nodes, including original CEL and skipped wrappers.
Only the regression test hashes the encoding. -/
def schemaText : Protovalidate.Schema.MessageRules → String
  | .pass => "-"
  | .atom a => reprStr a
  | .and x y => "(&" ++ schemaText x ++ schemaText y ++ ")"
  | .field d x => "(f" ++ reprStr d ++ schemaText x ++ ")"
  | .implicitField d x => "(i" ++ reprStr d ++ schemaText x ++ ")"
  | .each x => "(a" ++ schemaText x ++ ")"
  | .keys x => "(k" ++ schemaText x ++ ")"
  | .values x => "(v" ++ schemaText x ++ ")"
  | .item ig r x => "(t" ++ reprStr ig ++ toString r ++ schemaText x ++ ")"
  | .oneof names r => "(o" ++ String.intercalate "," names ++ toString r ++ ")"
  | .message name x => "(m" ++ reprStr name ++ schemaText x ++ ")"
