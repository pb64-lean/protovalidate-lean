module

public meta import Lean
meta import Protovalidate.Schema.Generated

/-! The standard-rule proof is independent of the plugin. Start with the
generic program theorem, then reduce the native comparisons at the given
storage width. A literal regex must also pass the kernel's admission check. -/

public meta section
namespace Protovalidate.Codegen
open Lean Lean.Elab.Command
open Schema Cel.Source.Compiler

private def comparisonProof (mode n : Ident) : CommandElabM (TSyntax `tactic) := do
  match mode.getId with
  | `ieee =>
    `(tactic| (
      try simp [* , List.exists_mem_cons, List.forall_mem_cons, - List.mem_cons,
        double_equal_right_bits $n, double_less_right_bits $n, double_less_left_bits $n,
        double_lessEqual_right_bits $n, double_lessEqual_left_bits $n, double_finite $n,
        ScalarEquality.double_equal $n]
      all_goals try simp [Primitives.ofCel, ScalarEquality.double_equal $n]))
  | `formats =>
    `(tactic| (
      have recs := Recognizes.sound (native := $n)
      simp (disch := decide +kernel) [Primitives.ofCel, recs.email, recs.hostname,
        recs.uri, recs.uriReference, recs.ip, recs.ipPrefix, recs.hostAndPort, recs.regex,
        Cel.contains, Cel.Contains.contains]))
  | _ =>
    `(tactic| (
      try simp [Primitives.ofCel, ScalarEquality.signed_equal, ScalarEquality.unsigned_equal,
        ScalarEquality.string_equal, ScalarEquality.boolean_equal, ScalarEquality.bytes_equal, ← UInt64.toNat_inj,
        Cel.Source.Primitives.bytes_toList_injective, Cel.Source.Primitives.bytes_beq,
        Cel.contains, Cel.Contains.contains]))

elab "pv_standard " name:ident "(" x:ident " : " ty:term ") " mode:ident
    "[" bounds:term,* "]"
    "(" annotation:term ") " "(" subject:term ") " "(" pred:term ")" : command => do
  let n := mkIdent `native
  let params ← match mode.getId with
    | `ieee => pure #[← `(bracketedBinder| [Floating $n]), ← `(bracketedBinder| [FloatingClassification])]
    | `formats => pure #[← `(bracketedBinder| [Recognizes $n])]
    | `plain => pure #[]
    | _ => throwError "unknown standard proof mode {mode}"
  let data := mkIdent (name.getId.appendAfter "Data")
  let check := mkIdent (name.getId.appendAfter "Check")
  let inst := mkIdent (name.getId.appendAfter "Verified")
  let finish ← comparisonProof mode n
  let order ← match bounds.getElems with
    | #[l,h,le,rev] => `(tactic| (
      set_option maxRecDepth 8192 in
      set_option exponentiation.threshold 2048 in
      have boundOrder : (Primitives.ofCel $n).doubleOrder.lessEqual $l $h = $le := by
        change (match (Cel.Source.Primitives.doubleNumber $l).compare (Cel.Source.Primitives.doubleNumber $h)
          with | .ok .lt | .ok .eq => true | _ => false) = $le
        decide +kernel
      set_option maxRecDepth 8192 in
      set_option exponentiation.threshold 2048 in
      have reversed : (Primitives.ofCel $n).doubleOrder.less $h $l = $rev := by
        change (match (Cel.Source.Primitives.doubleNumber $h).compare (Cel.Source.Primitives.doubleNumber $l)
          with | .ok .lt => true | _ => false) = $rev
        decide +kernel))
    | _ => `(tactic| skip)
  elabCommand (← `(@[expose] meta def $data : Standard := $annotation))
  elabCommand (← `(@[expose] meta def $name : Option Standard := some $data))
  elabCommand (← `(@[expose] meta def $check : Check $ty :=
    ⟨.atom (.standard $data), fun $x => $pred⟩))
  elabCommand (← `(meta instance $inst:ident ($n : Cel.Source.Primitives.Native)
      $params:bracketedBinder* : Check.Verified $n $check := by
    constructor
    intro $x:ident
    refine (Certificate.compiled $n $data $subject).congr ?_
    refine Iff.trans ?_ (Standard.program_valid (Primitives.ofCel $n) $data $subject).symm
    change ($check).pred $x ↔ Standard.Accepts (Primitives.ofCel $n) $data (Cel.Source.reflect $x)
    $order:tactic
    simp [- List.mem_cons, List.exists_mem_cons, List.forall_mem_cons, $check:ident, $data:ident, Standard.observe,
      NumericRules.Accepts, NumericRules.rangeHolds, NumericRules.ordered,
      NumericRules.lowerHolds, NumericRules.upperHolds, NumericOrder.int, NumericOrder.nat,
      EnumRules.Accepts, StringRules.Accepts, BytesRules.Accepts, LengthRules.Accepts,
      Cel.Source.reflect, Cel.Source.Reflect.reflect, Cel.uniqueBy, Cel.containsBy,
      Cel.toList, Cel.CollectionList.toList, List.pairwise_map, Std.HashMap.length_toList,
      Primitives.bytesPrefix_observes, Primitives.bytesSuffix_observes, Primitives.bytesContains_observes,
      Cel.Source.Primitives.bytes_toList_size, Cel.Source.Primitives.bytes_toList_injective,
      Cel.Source.Primitives.bytes_beq, String.size,
      Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj,
      Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj,
      UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    all_goals $finish:tactic
    all_goals try simp [and_assoc, and_left_comm, and_comm]
    all_goals first | rfl | (intros; assumption)))

end Protovalidate.Codegen
