module

public import Protovalidate.Schema.Meaning
public import Protovalidate.Cel.SourceCompilerNumeric

@[expose] public section

namespace Protovalidate.Schema.ScalarEquality

open Cel.Source

theorem signed_equal (native : Cel.Source.Primitives.Native) (a b : Int) :
    Cel.Source.Primitives.equal native (.signed a) (.signed b) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth,
    Cel.Source.Primitives.Number.equal, Cel.Source.Primitives.Number.compare]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_eq]

theorem unsigned_equal (native : Cel.Source.Primitives.Native) (a b : Nat) :
    Cel.Source.Primitives.equal native (.unsigned a) (.unsigned b) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth,
    Cel.Source.Primitives.Number.equal, Cel.Source.Primitives.Number.compare]
  apply Bool.eq_iff_iff.mpr
  simp [Int.compare_eq_eq]
  exact Int.ofNat_inj

theorem string_equal (native : Cel.Source.Primitives.Native) (a b : String) :
    Cel.Source.Primitives.equal native (.string a) (.string b) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth]

theorem boolean_equal (native : Cel.Source.Primitives.Native) (a b : Bool) :
    Cel.Source.Primitives.equal native (.boolean a) (.boolean b) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth]

theorem bytes_equal (native : Cel.Source.Primitives.Native) (a b : ByteArray) :
    Cel.Source.Primitives.equal native (.bytes a.toList) (.bytes b.toList) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth,
    Cel.Source.Primitives.bytes_beq_toList, Cel.Source.Primitives.comparisonNumbers?,
    Cel.Source.Primitives.numericValue?, bind, Option.bind]

theorem double_equal (native : Cel.Source.Primitives.Native) [Compiler.Floating native] (a b : Float) :
    Cel.Source.Primitives.equal native (.double a.toBits) (.double b.toBits) = .ok (a == b) := by
  simp [Cel.Source.Primitives.equal, Cel.Source.Primitives.equalAt, Cel.Source.Primitives.depth,
    (Compiler.Floating.ieee (native := native)).equal, Cel.floatEq]

end Protovalidate.Schema.ScalarEquality
