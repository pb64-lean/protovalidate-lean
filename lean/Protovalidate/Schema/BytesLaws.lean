module

public import Protovalidate.Schema.Meaning
public import Protovalidate.Cel.SourcePrimitiveLaws

@[expose] public section

namespace Protovalidate.Schema

open Cel.Source

theorem Primitives.bytesPrefix_observes (native : Cel.Source.Primitives.Native) (value pattern : ByteArray) :
    (Primitives.ofCel native).bytesPrefix value.toList pattern.toList = value.startsWith pattern := by
  have checked := Cel.Source.Primitives.bytes_startsWith native value pattern
  exact Value.boolean.inj (Except.ok.inj checked)

theorem Primitives.bytesSuffix_observes (native : Cel.Source.Primitives.Native) (value pattern : ByteArray) :
    (Primitives.ofCel native).bytesSuffix value.toList pattern.toList = value.endsWith pattern := by
  have checked := Cel.Source.Primitives.bytes_endsWith native value pattern
  exact Value.boolean.inj (Except.ok.inj checked)

theorem Primitives.bytesContains_observes (native : Cel.Source.Primitives.Native) (value pattern : ByteArray) :
    (Primitives.ofCel native).bytesContains value.toList pattern.toList = Cel.contains value pattern := by
  have checked := Cel.Source.Primitives.bytes_contains native value pattern
  exact Value.boolean.inj (Except.ok.inj checked)

end Protovalidate.Schema
