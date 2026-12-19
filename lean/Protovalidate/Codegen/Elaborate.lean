module

public import Protovalidate.Codegen.Certify
public meta import Protovalidate.Schema.Projection
public meta import Protovalidate.Schema.Check

/-! One proof boundary for all expressions. The same normalizer must
discharge both rails against the independently lowered Lean predicates.
There is no success path for an unresolved observation or proof goal. -/

public meta section
namespace Protovalidate.Codegen.CEL.Proof

open Lean Elab.Command
open Cel.Source Cel.Source.Compiler Cel.Semantics

-- Reduce the projections before traversing a certificate. Otherwise dsimp
-- revisits the full source expression and environment under each binder.
private def projectCertificate : Meta.Simp.DSimproc := fun e => do
  let some p ← Meta.unfoldDefinition? e | return .continue
  let some v ← Meta.withTransparency .default (Meta.reduceProj? p) | return .continue
  return .visit v

dsimproc_decl reduceValue (ValueCertificate.value _) := projectCertificate
dsimproc_decl reducePredicates (BooleanCertificate.predicates _) := projectCertificate

-- Once a conditional or lookup has selected its value, reduce the null
-- test only if the reflected constructor determines it definitionally.
dsimproc_decl reduceNull (isNull _) := fun e => do
  let v ← Meta.withTransparency .default (Meta.whnf e)
  if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then return .done v
  return .continue

private def proofOf (code : T) : M T := do
  `(by
    classical
    refine BooleanCertificate.certify $code _ _ ?_ ?_
    all_goals
      dsimp only [↓ reduceValue, ↓ reducePredicates, Unary.run, Binary.run, Ternary.run,
        Index.run, Cel.boolEq, Cel.existsOne, AsList.toList, NumericView.value, array_add_append,
        Projection.cast, ReadPath.get, HasPath.test,
        Schema.Object.Read.get, Schema.Object.Has.test, Schema.Object.Leaf.get,
        Schema.Object.Branch.get, Schema.Object.Slot.present, Option.getD_some,
        ElementEquality.compare, Elements.values, Cel.containsBy, Cel.toList,
        Cel.CollectionList.toList, MapProbe.matchesKey, MembershipEquality.compare, RecursiveEq.compare,
        AsObservedMap.observe, ObservedMap.map, ObservedMap.rekey, ObservedMap.ofList,
        PairSequenceCertificate.nil, PairSequenceCertificate.cons,
        SequenceCertificate.nil, SequenceCertificate.cons,
        BooleanPredicates.literal, BooleanPredicates.not, BooleanPredicates.and,
        BooleanPredicates.or, BooleanPredicates.all, BooleanPredicates.any, id]
      -- Preserve shared conditions while matching the two Option computations.
      -- Reassociating binds first expands each continuation under its branches.
      try (solve |
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_none,
          Option.map_some, Option.map_eq_bind, Function.comp_def, id_eq,
          Option.bind_fun_some, guarded_get, List.toList_toArray, Array.toList_append,
          List.mapM_cons, List.mapM_nil, bind_lookup, bind_dite_none, dite_eq_ite, bind_guarded,
          ne_eq, decide_not, Bool.decide_eq_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, iff_self]
        try simp only [array_index_preserves, list_index_preserves, Cel.Semantics.index,
          Array.getElem?_toList, List.getElem?_toArray, List.size_toArray, Array.mem_toList_iff,
          guarded_get, Option.bind_fun_some, Int64.reduceToInt, Int.reduceLT,
          Int.reduceToNat, ↓reduceIte, guard_eq_some, dite_guard_eq_some, Option.some.injEq,
          decide_eq_true_eq, decide_eq_false_iff_not, quantify_singleton, iff_self]
        try simp only [← Bool.beq_eq_decide_eq, ← Array.beq_toList, List.toList_toArray,
          beq_listCompare, Option.bind_assoc, Option.bind_some, bind_guarded, Option.bind_fun_some,
          Array.toList_append, quantify_singleton, List.getElem?_toArray, guarded_get, iff_self])
      try simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some,
        option_filterM_some, option_mapM_some, option_mapM_id, id_eq, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, quantify_singleton, logical_some, quantify_all_some, quantify_exists_some,
        reflect_value, ↓ reduceNull, Schema.Object.reflect_receiver, Schema.Object.message_not_null]
      -- Match dependent guards before rewriting indexed lookups into existentials.
      try (solve |
        try simp only [Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Option.bind_assoc,
          Function.comp_def, Option.bind_some, Option.bind_none, ↓reduceIte, id_eq]
        simp only [Compiler.bind_guard, Cel.Source.bind_guard, guard_eq_some, dite_eq_ite, Bool.false_eq_true,
          Option.some.injEq, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
        try simp only [← Array.isEqv_toList, Array.toList_map, List.toList_toArray,
          isEqv_listCompare, listCompare_map_left, listCompare_map_right]
        -- Normalize a literal filter under a lookup before simplifying its
        -- dependent guard. The array and list get proofs have distinct types.
        try (solve |
          simp only [array_index_preserves, list_index_preserves, Cel.Semantics.index,
            Int64.reduceToInt, Int.reduceLT, Int.reduceToNat, ↓reduceIte]
          simp only [List.filter_toArray, List.filter_cons, List.filter_nil]
          try simp only [id_eq, ← beq_listCompare, ← Array.beq_toList, ← Array.toList_inj,
            List.toList_toArray, decide_eq_true_eq, beq_iff_eq]
          split <;> simp_all)
        try simp +contextual [listCompare_cons_right, listCompare_nil_right, String.size,
          Int32.le_iff_toInt_le, Int64.le_iff_toInt_le,
          Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, bounded_bmod, exists_prop_of_true]
        try (solve | simp only [← Nat.ToInt.natCast_ofNat, Int.ofNat_le, Int.ofNat_lt])
        all_goals first
          | rfl
          | (solve | simp_all [Option.isSome_bind] <;> omega)
          | (solve | intro h; split <;> simp_all [ObservedMap.ofList, bounded_bmod] <;>
              split <;> simp_all [ObservedMap.ofList]))
      -- For traversals use the list and map laws before splitting guards.
      try simp only [Option.bind_assoc, Option.bind_some, Option.bind_none, Option.map_some,
        Option.map_none, Function.comp_def, dynamic_array_lookup, array_index_preserves,
        list_index_preserves, Cel.Semantics.index, option_mapM_guard, option_mapM_some, option_mapM_id,
        option_filterM_guard, option_filterM_some, ← Array.isEqv_toList, Array.toList_map,
        Array.toList_filter, array_filter_length, Array.size_map, List.length_map]
      try (solve | simp only [listEqBy_compare, ← Array.beq_toList, Array.toList_map,
        isEqv_listCompare, beq_listCompare, listCompare_map_left, listCompare_map_right,
        List.any_map, Function.comp_def, Cel.floatEq, numeric_equal_signed,
        numeric_equal_unsigned, ← Bool.beq_eq_decide_eq, id_eq] <;>
          simp [listCompare_cons_left, listCompare_cons_right, listCompare_nil_left, listCompare_nil_right,
            ← mapEqWith_same, ObservedMap.ofList])
      try (solve | simp [← beq_listCompare, ← Array.beq_toList, List.filter_cons])
      try (solve | simp [conditional_true, conditional_false, Option.isSome_iff_ne_none,
        imp_iff_not_or])
      try simp only [mapM_outcome, filterM_outcome]
      repeat' first
        | (solve | simp_all [option_bool_guard])
        | (split <;> simp_all [option_bool_guard])
      all_goals
        try subst_vars
        try simp_all [option_bool_guard, quantify_singleton, quantify_result, logical_result, guard_eq_some,
          reflect_value, ↓ reduceNull, Schema.Object.reflect_receiver, Schema.Object.message_not_null,
          Cel.uniqueBy, Cel.floatEq, String.size, List.pairwise_map,
          BooleanPredicates.error, Int32.le_iff_toInt_le, Int64.le_iff_toInt_le,
          Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, ← UInt32.toNat_inj, ← UInt64.toNat_inj]
        try simp only [Option.bind_eq_some_iff, Option.some.injEq, getElem?_eq_some_iff,
          and_assoc, exists_and_left, exists_and_right, exists_eq_left]
        try simp +contextual (disch := omega) [bounded_bmod, exists_prop_of_true]
        try (solve | simp_all +decide [conditional_true, conditional_false])
        try (solve | simp only [exists_guard, exists_prop_of_true, iff_self, implies_true])
        try rfl
        -- Compare map entries after the conditional has been selected.
        try (solve |
          try simp only [← Array.beq_toList, Array.toList_map, beq_listCompare,
            ← Array.isEqv_toList, isEqv_listCompare, listEqBy_compare, listCompare_map_left,
            listCompare_map_right, List.map_id_fun]
          try simp only [listCompare_cons_left, listCompare_cons_right, listCompare_nil_left,
            listCompare_nil_right]
          simp_all +contextual [Cel.mapEqWith, mapMatches_expand, ← mapEqWith_same, flip,
            ← Std.HashMap.all_toList, ← Std.HashMap.any_toList, List.countP_map,
            Std.HashMap.toList_insert_perm.countP_eq, Std.HashMap.toList_map.countP_eq,
            Std.HashMap.ofList_cons, Std.HashMap.insertMany_cons, Std.HashMap.getElem_insert,
            Std.HashMap.getElem?_insert, Std.HashMap.size_insert,
            Std.HashMap.toList_insert_perm.all_eq, Std.HashMap.toList_insert_perm.any_eq,
            Std.HashMap.toList_map.all_eq, Std.HashMap.toList_map.any_eq, List.all_map, List.any_map,
            Array.toList_map, listCompare, Function.comp_def, Bool.beq_eq_decide_eq, ← UInt64.toNat_inj,
            List.filter_cons, logical_some])
        try omega
        try simp only [← Array.toList_inj, Array.toList_map, Array.toList_append,
          ← Bool.beq_eq_decide_eq, ← beq_listCompare, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
        try (solve | simp [← Array.eq_toArray])
        try (solve | simp (disch := omega) [← Int64.toInt_inj, bounded_bmod, Int.bmod_eq_of_le] <;> omega)
        try (solve | simp [quantify_all, quantify_exists] <;> split <;> simp_all <;> grind)
        all_goals first | rfl | grind [Option.isSome_iff_ne_none] | (symm; apply option_exists_get <;> assumption))

abbrev B := TSyntax `Lean.Parser.Term.bracketedBinder

-- A required scalar and an implicit scalar have the same Lean projection.
-- Test the verified slot on an arbitrary present parent, without introducing
-- its meta definition into the executable predicate.
private def resolvePresence (test : Bool) : Checked → MetaM Checked
  | .node e t xs field direct sparse fromField => do
    let args ← (xs.map (resolvePresence (e matches .call "has" ..))).mapM id
    let rebuild := fun f => Checked.node e t args f direct sparse fromField
    let (true, .select _ key _, [x], some f) := (test, e, args, field) | return rebuild field
    let .msg _ (some owner) := x.ty | return rebuild field
    unless f.implicitPresence && f.ty.scalar do return rebuild field
    let required ← Meta.withLocalDeclD `m (mkConst owner) fun m => do
      let v ← Meta.mkAppM ``Option.some #[m]
      let p ← Meta.mkAppM ``Schema.Object.Slot.present #[mkStrLit key, v]
      Meta.isDefEq p (mkConst ``Bool.true)
    return rebuild (some {f with implicitPresence := !required})

def declare (name : Ident) (input : T) (ctx : Context) (original : Cel.Source.Expr)
    (extra : Array B := #[]) (rule : Option String := none) : M Unit := do
  let tree ← match check {ctx with clock := true, closed := true, batch := false} original with
    | .ok x => pure x
    | .error e => throwError "{e}"
  let tree ← if rule.isSome then liftTermElabM (resolvePresence false tree) else pure tree
  let clock := (freeNames original).contains "now"
  let n := mkIdent `native
  let e := mkIdent `environment
  let time := mkIdent `evaluationTime
  let binder := if rule.isSome then "value" else "x"
  -- The schema API fixes the outer binder. Reserve it while allocating
  -- comprehension variables even if the source also calls one "value".
  let reserved := ["native","environment"] ++ (if rule.isSome then [binder] else [])
  let subject := rule.map (fun _ => binder)
  -- Standalone theorem statements expose the original guard propositions.
  -- A generated rule shares the executable forms used by the validator.
  let trans ← match translate tree binder "evaluationTime" reserved [] subject (directGuards := rule.isNone) with
    | .ok t => pure t
    | .error err => throwError "{err}"
  let x := mkIdent (subject.getD trans.binder).toName
  let timeArg ← if clock then do
    pure #[← `(bracketedBinder| ($time : Cel.Timestamp))]
    else pure #[]
  let mut params := timeArg ++ extra
  let mut args := #[n]
  if clock then
    params := params.push (← `(bracketedBinder| [Clock $n $time]))
    args := args.push time
  for c in (requirements tree).eraseDups.mergeSort do
    let cls := mkIdent (.str `Cel.Source.Compiler c)
    params := params.push (← if c == "FloatingClassification" then
      `(bracketedBinder| [$cls]) else `(bracketedBinder| [$cls $n]))
  args := args ++ #[e,x]
  let mut obs : Array B := #[]
  if clock then
    let h := mkIdent `clockObserved
    obs := obs.push (← `(bracketedBinder| ($h : $e "now" = some (.timestamp (Primitives.Native.now $n)))))
    args := args.push h
  let observed := mkIdent `observed
  args := args.push observed
  let binders := #[← `(bracketedBinder| ($n : Primitives.Native))] ++ params ++
    #[← `(bracketedBinder| ($e : Cel.Source.Environment)), ← `(bracketedBinder| ($x : $input))] ++
    obs ++ #[← `(bracketedBinder| ($observed : $e "this" = some (reflect $x)))]
  let yes ← term (if rule.isSome then trans.predicate else trans.code.yes)
  let no ← term trans.code.no
  -- Require an executable decision for both rails outside the classical proof.
  elabCommand (← `(example $timeArg:bracketedBinder* ($x : $input) :
    Decidable (($yes) ∧ ($no)) := inferInstance))
  let ast ← source original
  let fuel := Lean.quote (depth original)
  let both := mkIdent (name.getId.appendAfter "_checked")
  if let some raw := rule then
    if clock then throwError "validator cannot depend on now"
    let env ← `(Cel.Source.Environment.forValue $n (reflect $x))
    let code ← (← build ⟨n,env,x,time,[]⟩ (depth original) tree).boolean
    let proof ← proofOf code
    let acceptsName := mkIdent (name.getId.appendAfter "_preserves")
    let bs := #[← `(bracketedBinder| ($n : Primitives.Native))] ++ params ++
      #[← `(bracketedBinder| ($x : $input))]
    elabCommand (← `(@[expose] meta def $name : Schema.CelRule :=
      ⟨$(Lean.quote raw), $ast, $fuel⟩))
    elabCommand (← `(theorem $both $bs:bracketedBinder* :
      Certified $n $env $fuel $ast $yes $no := $proof))
    elabCommand (← `(theorem $acceptsName $bs:bracketedBinder* :
      ($yes) ↔ accepts (eval $n $fuel $env $ast) := Certified.acceptance ($both $n $x)))
    let checkName := mkIdent (name.getId.appendAfter "Check")
    let inst := mkIdent (name.getId.appendAfter "Verified")
    elabCommand (← `(@[expose] meta def $checkName : Schema.Check $input :=
      ⟨.atom (.cel $name), fun $x => $yes⟩))
    elabCommand (← `(meta instance $inst:ident ($n : Primitives.Native) $params:bracketedBinder* :
        Schema.Check.Verified $n $checkName :=
      ⟨fun $x => Schema.Certificate.checked $name ($both $n $x)⟩))
    return
  let code ← (← build ⟨n,e,x,time,[]⟩ (depth original) tree).boolean
  let proof ← proofOf code
  elabCommand (← `(theorem $both $binders:bracketedBinder* :
    Certified $n $e $fuel $ast $yes $no := $proof))
  elabCommand (← `(theorem $name $binders:bracketedBinder* :
    ($yes) ↔ accepts (eval $n $fuel $e $ast) := Certified.acceptance ($both $args:ident*)))

end Protovalidate.Codegen.CEL.Proof
