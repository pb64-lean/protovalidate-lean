module

import Protovalidate.Cel

namespace Protovalidate.Codegen

public def trimSpace (s : String) := Cel.trimSpace s

/-- Boolean flag values accepted by both original command-line tools. -/
public def flagBool? : String → Option Bool
  | "1" | "t" | "T" | "true" | "True" | "TRUE" => some true
  | "0" | "f" | "F" | "false" | "False" | "FALSE" => some false
  | _ => none

end Protovalidate.Codegen
