module

import Protovalidate.Codegen.Plugin

/-- Protoc supplies the complete descriptor closure on stdin. Report
generation errors via CodeGeneratorResponse.error, as required by protoc. -/
public def main : IO UInt32 := do
  let request ← (← IO.getStdin).readBinToEnd
  match (Protovalidate.Codegen.response request).encode with
  | .error e =>
    IO.eprintln s!"protoc-gen-lean-protovalidate: response encoding failed: {e}"
    return 1
  | .ok bytes =>
    (← IO.getStdout).write bytes
    return 0
