import Lean
import TratadoAnalisis.Cauchy.Chapter10Absolute
import TratadoAnalisis.Cauchy.Chapter10Bisection
import TratadoAnalisis.Cauchy.Chapter10Completion
import TratadoAnalisis.Cauchy.Chapter10Diagonal
import TratadoAnalisis.Cauchy.Chapter10EffectiveDiagonal
import TratadoAnalisis.Cauchy.Chapter10Enumeration
import TratadoAnalisis.Cauchy.Chapter10Numerals
import TratadoAnalisis.Cauchy.Chapter10Selector
import TratadoAnalisis.Cauchy.Chapter10Density

/-! Capítulo 10. Grafos sobre los portadores originales y diagonal con datos. -/

universe u

open TratadoAnalisis.Cauchy
open Chapter08FractionCodes Chapter08EffectiveModuli Chapter09Field Chapter09Quotient
open Chapter10Absolute Chapter10Bisection Chapter10Completion Chapter10Diagonal
open Chapter10EffectiveDiagonal Chapter10Enumeration Chapter10Numerals Chapter10Selector Chapter10Density
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.AbstractCompleteness.Chapter04Completion

#check absoluteValue_iff
#check absoluteValueFunction_isFunction
#check pairCodeFunction_injective
#check pairDecodeFunction_default
#check pairDecodeFunction_surjective
#check integerEnumerationFunction_surjective
#check safeIntegerEnumerationFunction_isFunction
#check rationalEnumerationSequence_surjectiveTriple
#check admissibleIndices_nonempty_iff
#check leastAdmissible_exists_unique
#check approximationFunction_isFunction
#check approximationFunction_at_minimum
#check approximationFunction_of_nonpositive
#check diagCFunction_value_iff
#check diagCFunction_cauchy
#check embeddedRationalSequence_eq_compose
#check limitFunction_isFunction
#check limitFunction_diagCClass
#check diagonal_error
#check diagonal_same_limit
#check effective_limit
#check numeral_embedding
#check archimedean_graph
#check bisectFunction_branches
#check recursion_value_iff
#check bisectPair_existsUnique
#check numeral_mul_width_le
#check width_eventually_positive_lt
#check supremum_of_ne_empty
#check upperBound_iff
#check supremum_iff
#check supremumProperty_iff_positive
#check cauchyCompleteOrderedField
#check cauchy_ordered_completion
#check rationalEmbedding_dense
#check cauchy_embedding_image_dense
#check cauchy_embedding_between

#guard pairDecode 3 == (0, 0)
#guard pairDecode (pairCode 1 2) == (1, 2)
#guard compareRatCodes (rationalEnumerationCodes 0) (fractionOfNat 0) == .eq
#guard compareRatCodes (rationalEnumerationCodes (pairCode (pairCode 1 0) 0)) (fractionOfNat 1) == .eq
#guard compareRatCodes (diagonalCodes (fun _ e => e) 2) (dyadicFraction 2) == .eq
#guard diagonalModulusCodes (fun _ => 0) (fractionOfNat 1) == 3
#guard diagonalModulusCodes (fun _ => 7) (fractionOfNat 1) == 7

example : EvaluatesSequence rationalEnumerationCodes rationalEnumerationSequence.{u} :=
  rationalEnumerationCodes_spec

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple cauchyRealSequences RationalSequences.rationalSequences (diagCFunction.{u} em) :=
  diagCFunction_isFunction em

example (em : ∀ p : Prop, p ∨ ¬p) {s mu : ZFSet.{u}}
    {approx : Nat → FractionCodes → FractionCodes} {outer : FractionCodes → Nat}
    (ha : Approximates approx s) (hm : OuterModulus s mu) (ho : EvaluatesModulus outer mu) :
    EvaluatesSequence (diagonalCodes approx) (diagonalSequence.{u} approx) ∧
    CauchySequences.IsCauchyModulus (diagonalSequence.{u} approx) (diagonalModulus outer) ∧
    EvaluatesModulus (diagonalModulusCodes outer) (diagonalModulus.{u} outer) :=
  ⟨diagonalCodes_spec approx, diagonalModulus_correct em ha hm ho, diagonalModulusCodes_spec outer⟩

example (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u}) :
    IsFunctionTriple classPairs classPairs (bisectFunction em A) :=
  bisectFunction_isFunction em A

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion cauchyQuotientTA.{u} CauchyQuotient.zero.val
      CauchyQuotient.one.val CauchyAdd CauchyMul CauchyLE rationalEmbeddingFunction :=
  cauchy_rational_ordered_completion em

/- Se inspeccionan tipos y cuerpos, incluidas pruebas privadas y auxiliares generadas.
   La aplicación posterior de §4.8.3 se comprueba en una pasada separada. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let cauchyPrefix := "TratadoAnalisis.Cauchy."
  let historical09 := #["Equivalence", "Quotient", "Ring", "Inverse", "Order", "RationalEmbedding",
    "OrderedField"]
  let extra09 := #["Chapter09NullSequences", "Chapter09Tails", "Chapter09Quotient",
    "Chapter09SafeReciprocal", "Chapter09Inverse", "Chapter09Order", "Chapter09Field"]
  let previous := historical09 ++ extra09
  let previousModules := (previous ++ #["RationalSequences", "SequenceOperations", "RationalDistance",
    "RationalConvergence", "CauchySequences", "ConvergentIsCauchy", "BoundedSequences", "Bisection",
    "BisectionInvariants", "BisectionWidths", "SequentialIncompleteness", "Chapter08FractionCodes",
    "Chapter08Bisection", "Chapter08Width", "Chapter08EffectiveModuli"]).map (cauchyPrefix ++ ·)
  let interfaces := #[``TratadoAnalisis.AbstractCompleteness.Chapter04Completion.IsOrderedFieldEmbeddingTriple,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.StrictFromLeManual,
    ``TratadoAnalisis.Dedekind.EmbeddingField.rationals_orderedField,
    ``TratadoAnalisis.Dedekind.EmbeddingField.rationals_field,
    ``TratadoAnalisis.Dedekind.EmbeddingField.rationalAdd_group,
    ``TratadoAnalisis.Dedekind.FieldPredicates.IsOrderedFieldFoundational,
    ``TratadoAnalisis.Dedekind.FieldPredicates.IsTotalOrderFoundational,
    ``TratadoAnalisis.Dedekind.FieldPredicates.IsFieldFoundational,
    ``TratadoAnalisis.Dedekind.FieldPredicates.IsAbelianGroupFoundational,
    ``TratadoAnalisis.Dedekind.FieldPredicates.IsBinaryOperationFoundational,
    ``TratadoAnalisis.Dedekind.FieldPredicates.RelUnit,
    ``TratadoAnalisis.Dedekind.FieldPredicates.RelCommutative,
    ``TratadoAnalisis.Dedekind.FieldPredicates.RelAssociative,
    ``TratadoAnalisis.Dedekind.FieldPredicates.RelDistributive]
  let abstractBridges := #[
    ``TratadoAnalisis.AbstractCompleteness.Chapter04Field.canonicalNumeralTriple,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.CanonicalNumeralGraphManual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.NumeralStepGraphManual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.canonicalNumeralGraph_zero_manual,
    ``TratadoAnalisis.AbstractCompleteness.Chapter04Field.canonicalNumeralTriple_value_iff_graph,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.canonicalNumeralGraph_succ_manual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.numeralStepGraph_isFunc_manual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.numeralStepGraph_mem_iff_manual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.IsArchimedeanGraphEditorialManual,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.IsUpperBound,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.HasSupremumProperty,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.IsSupremum,
    ``TratadoAnalisis.AbstractCompleteness.Equivalences.HasSupremumPropertyPositive,
    ``TratadoAnalisis.AbstractCompleteness.Equivalences.supremum_iff_positive,
    ``TratadoAnalisis.AbstractCompleteness.Equivalences.ne_empty_implies_inhabited,
    ``TratadoAnalisis.AbstractCompleteness.Equivalences.inhabited_implies_ne_empty,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.IsCompleteOrderedFieldFoundational,
    ``TratadoAnalisis.AbstractCompleteness.Chapter04Completion.IsRationalOrderedCompletion,
    ``TratadoAnalisis.AbstractCompleteness.Manual0008.IsAdditiveOpposite,
    ``TratadoAnalisis.AbstractCompleteness.AbsoluteValue.IsAbsoluteValue]
  let historical := #["InternalCauchy", "RationalEnumeration", "RationalApproximants",
    "RationalScale", "Diagonal", "Convergence", "SequentialCompleteness", "Algebra",
    "Archimedean", "NestedIntervals", "SupremumBoundary", "BisectionCompletion",
    "OrderedCompletion", "Density"]
  let bridges := #["Chapter10Absolute", "Chapter10Bisection", "Chapter10Completion",
    "Chapter10Diagonal", "Chapter10EffectiveDiagonal", "Chapter10Enumeration",
    "Chapter10Numerals", "Chapter10Selector"]
  let declarations := env.constants.toList.map Prod.fst
  let mut audited : Nat := 0
  let mut roots : Nat := 0
  let mut allowedModules := previousModules
  for group in #[historical, bridges, #["Chapter10Density"]] do
    let mut pending := #[]
    allowedModules := allowedModules ++ group.map (cauchyPrefix ++ ·)
    for chapter in group do
      let some idx := env.getModuleIdx? (cauchyPrefix ++ chapter).toName | throwError "Missing {chapter}"
      let names := declarations.filter fun name => env.getModuleIdxFor? name == some idx
      if names.isEmpty then throwError "No declarations in {chapter}"
      pending := pending ++ names.toArray
      for name in names.toArray.qsort Name.lt do
        for axiomName in ← collectAxioms name do
          unless #[`propext, `Quot.sound].contains axiomName do
            throwError "{name} uses {axiomName}"
        if !historical.contains chapter then
          elabCommand (← `(#print axioms $(mkIdent name)))
          audited := audited + 1
    roots := roots + pending.size
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if !visited.contains name then
        visited := visited.insert name
        let some idx := env.getModuleIdxFor? name | continue
        let owner := env.header.moduleNames[idx.toNat]!.toString
        if (owner.startsWith cauchyPrefix && !allowedModules.contains owner) ||
            owner.startsWith "TratadoAnalisis.Chapter7_0010." || owner.startsWith "TratadoAnalisis.Bridges." ||
            owner.startsWith "Mathlib.Data.Real." || name == `Real || name.toString.startsWith "Real." then
          throwError "Chapter 10 uses {name} from {owner}"
        if owner.startsWith "TratadoAnalisis.Dedekind." &&
            (group == historical || !interfaces.contains name) then
          throwError "Unexpected Dedekind dependency: {name}"
        if owner.startsWith "TratadoAnalisis.Abstract." && !group.contains "Chapter10Density" &&
            (group == historical || !(interfaces.contains name || abstractBridges.contains name)) then
          throwError "Unexpected abstract dependency before density: {name}"
        if owner.startsWith "TratadoAnalisis." then
          let some declaration := env.find? name | throwError "Cannot inspect {name}"
          for dependency in declaration.getUsedConstantsAsSet do
            pending := pending.push dependency
  logInfo m!"PASS Chapter 10 dependencies: {roots} roots, {audited} new declarations"
