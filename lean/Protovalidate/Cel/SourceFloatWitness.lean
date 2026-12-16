module

public import Protovalidate.Cel.SourceCompilerNumeric
public import Protovalidate.Cel.SourceFloatConversions
import all Init.Data.SInt.Float

deriving instance Inhabited for Cel.Source.Primitives.Native

@[expose] public section

namespace Cel.Source.Compiler

open Primitives

/-- Interpret the IEEE facilities with Lean's actual binary64 operations,
leaving every unrelated descriptor and recognizer operation unchanged. -/
def leanIEEE (base : Native) : Native := { base with
  doubleAdd := fun a b => (Float.ofBits a + Float.ofBits b).toBits
  doubleSub := fun a b => (Float.ofBits a - Float.ofBits b).toBits
  doubleMul := fun a b => (Float.ofBits a * Float.ofBits b).toBits
  doubleDiv := fun a b => (Float.ofBits a / Float.ofBits b).toBits
  doubleFromInt := fun n => (Float.Model.ofInt n).toBits
  doubleFromNat := fun n => (Float.Model.ofNat n).toBits
  doubleParse := Cel.Decimal.parseBits?
  doubleFormat := Cel.Decimal.formatBits
}

theorem floating_classification : FloatingClassification := by
  have zero : (0 : Float).toModel.unpack = .zero .positive := by rfl
  constructor
  · intro a
    rw [Binary64.number]
    change _ = a.toModel.unpack.isNaN
    cases a.toModel.unpack <;> try cases ‹Float.Model.UnpackedFloat.Sign›
    all_goals rfl
  · intro a
    rw [Binary64.number]
    change _ = a.toModel.unpack.isInf
    cases a.toModel.unpack <;> try cases ‹Float.Model.UnpackedFloat.Sign›
    all_goals rfl
  · intro a
    simp only [Binary64.number, GT.gt, Binary64.lt_iff, zero]
    change _ = (a.toModel.unpack.isInf && _)
    cases a.toModel.unpack <;> try cases ‹Float.Model.UnpackedFloat.Sign›
    all_goals rfl
  · intro a
    simp only [Binary64.number, Binary64.lt_iff, zero]
    change _ = (a.toModel.unpack.isInf && _)
    cases a.toModel.unpack <;> try cases ‹Float.Model.UnpackedFloat.Sign›
    all_goals rfl

theorem floating_contracts (base : Native) :
    Floating (leanIEEE base) ∧ FloatingClassification ∧
    FloatingParsing (leanIEEE base) ∧ FloatingText (leanIEEE base) := by
  refine ⟨⟨?_, Binary64.asymmetric, Binary64.le_iff_not_lt, Binary64.unordered,
    Binary64.float_bits⟩, floating_classification, ⟨fun _ => rfl⟩, ⟨fun _ => rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, Binary64.neg, Binary64.equal, Binary64.order, Binary64.toInt,
    Binary64.toUInt, ?_, ?_⟩
  all_goals intros; simp only [leanIEEE, Binary64.of_bits]
  all_goals rfl

/-- The joint floating-point contract has a concrete witness, with no
hypotheses about a native backend, a descriptor, or a generated expression. -/
theorem floating_nonvacuous : ∃ native : Native, Floating native ∧ FloatingClassification ∧
    FloatingParsing native ∧ FloatingText native :=
  ⟨leanIEEE default, floating_contracts default⟩

end Cel.Source.Compiler
