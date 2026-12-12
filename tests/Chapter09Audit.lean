import Lean
import TratadoAnalisis.Cauchy.Chapter09Field
import TratadoAnalisis.Cauchy.Chapter09SafeReciprocal
import TratadoAnalisis.Cauchy.Chapter09Tails

/-! El cuerpo de Cauchy, sus grafos y el cálculo sobre nombres racionales. -/

universe u

open TratadoAnalisis.Cauchy
open BoundedSequences CauchySequences RationalSequences SequenceOperations
open Chapter08EffectiveModuli Chapter08FractionCodes
open Chapter09Field Chapter09Inverse Chapter09NullSequences Chapter09Order
open Chapter09Quotient Chapter09SafeReciprocal Chapter09Tails
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Foundations.UnaryQuotient (SurjectiveTriple)
open TratadoAnalisis.Rationals.ExecutableTrichotomy

#check mem_nullSequences_iff_abs
#check ofSequence_eq_of_same_tail
#check exists_pointwise_lt_same_class
#check cauchyAddFunction_existsUnique
#check cauchyMulFunction_existsUnique
#check cauchyNegFunction_existsUnique
#check cauchySubFunction_existsUnique
#check safeReciprocalFunction_value_iff
#check safeInvCodes_zero
#check safeInvCodes_nonzero
#check safeInvCodes_spec
#check inverseFunction_exists_unique
#check inverseFunction_value_iff
#check eventual_sign_of_not_null
#check ofSequence_lt_iff_positive_difference
#check rationalEmbeddingFunction_inv
#check rationalEmbeddingFunction_lt_iff
#check cauchyOrderedField
#check rationalEmbeddingFunction_orderedFieldTriple

example {left right : ZFSet.{u}} (bounded : RationalBounded left) (null : right ∈ nullSequences) :
    seqMul left right ∈ nullSequences :=
  seqMul_mem_nullSequences_of_bounded bounded null

example : SurjectiveTriple cauchySequences cauchyQuotientTA cauchyProjection.{u} :=
  cauchyProjection_surjective

example (left right : RationalCauchySequence.{u}) :
    FunctionValue classPairs cauchyQuotientTA cauchyAddFunction
      (ZFSet.pair (CauchyQuotient.ofSequence left).val (CauchyQuotient.ofSequence right).val)
      (CauchyQuotient.ofSequence (left.add right)).val :=
  (cauchyAddFunction_value_iff _ _).mpr (congrArg Subtype.val
    (CauchyQuotient.add_ofSequence left right).symm)

example (left right : CauchyQuotient.{u}) : CauchyLE left.val right.val ↔ left.le right :=
  cauchyOrder_iff left right

example (left right : RationalCauchySequence.{u})
    (margin : EventualPositiveMargin (seqSub right.val left.val)) :
    (CauchyQuotient.ofSequence left).lt (CauchyQuotient.ofSequence right) :=
  ofSequence_lt_of_positive_difference margin

private def zeroAlt : FractionCodes := ⟨(2, 2), (0, 1), by decide⟩
private def threeOverNegTwo : FractionCodes := ⟨(3, 0), (0, 2), by decide⟩
private def negSixOverFour : FractionCodes := ⟨(0, 6), (4, 0), by decide⟩
private def negTwoOverThree : FractionCodes := ⟨(0, 2), (3, 0), by decide⟩

#guard compareRatCodes (safeInvCodes (fractionOfNat 0)) (fractionOfNat 0) == .eq
#guard compareRatCodes (safeInvCodes zeroAlt) (fractionOfNat 0) == .eq
#guard compareRatCodes (safeInvCodes (fractionOfNat 2)) (dyadicFraction 1) == .eq
#guard compareRatCodes (safeInvCodes threeOverNegTwo) negTwoOverThree == .eq
#guard compareRatCodes (safeInvCodes threeOverNegTwo) (safeInvCodes negSixOverFour) == .eq
#guard compareRatCodes (safeInvCodes (safeInvCodes negSixOverFour)) threeOverNegTwo == .eq
#guard compareRatCodes (safeReciprocalCodes fractionOfNat 2) (dyadicFraction 1) == .eq

example {left right : FractionCodes} (equal : ratClassOfCodes.{u} left = ratClassOfCodes right) :
    ratClassOfCodes.{u} (safeInvCodes left) = ratClassOfCodes (safeInvCodes right) :=
  safeInvCodes_congr equal

example {terms : Nat → FractionCodes} {input : ZFSet.{u}}
    (rational : input ∈ rationalSequences) (correct : EvaluatesSequence terms input) :
    EvaluatesSequence (safeReciprocalCodes terms) (safeReciprocal input) :=
  safeReciprocalCodes_spec rational correct

/- Se inspeccionan también auxiliares privados y ecuaciones generadas. Las excepciones
   para los predicados generales y las leyes de ℚ se recorren hasta sus dependencias. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let cauchyPrefix := "TratadoAnalisis.Cauchy."
  let existing := #["Equivalence", "Quotient", "Ring", "Inverse", "Order", "RationalEmbedding",
    "OrderedField"]
  let additions := #["Chapter09NullSequences", "Chapter09Tails", "Chapter09Quotient",
    "Chapter09SafeReciprocal", "Chapter09Inverse", "Chapter09Order", "Chapter09Field"]
  let chapters := existing ++ additions
  let allowedModules := (chapters ++ #["RationalSequences", "SequenceOperations", "RationalDistance",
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
  let mut pending := #[]
  let declarations := env.constants.toList.map Prod.fst
  let mut audited := 0
  for chapter in chapters do
    let some idx := env.getModuleIdx? (cauchyPrefix ++ chapter).toName | throwError "Missing {chapter}"
    let names := declarations.filter fun name => env.getModuleIdxFor? name == some idx
    if names.isEmpty then throwError "No declarations in {chapter}"
    pending := pending ++ names.toArray
    if additions.contains chapter then
      for name in names.toArray.qsort Name.lt do
        for axiomName in ← collectAxioms name do
          unless #[`propext, `Quot.sound].contains axiomName do
            throwError "{name} uses {axiomName}"
        elabCommand (← `(#print axioms $(mkIdent name)))
      audited := audited + names.length
  let roots := pending.size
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
          ((owner.startsWith "TratadoAnalisis.Dedekind." || owner.startsWith "TratadoAnalisis.Abstract.") &&
            !interfaces.contains name) || owner.startsWith "Mathlib.Data.Real." ||
          name == `Real || name.toString.startsWith "Real." then
        throwError "Chapter 9 uses {name} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some declaration := env.find? name | throwError "Cannot inspect {name}"
        for dependency in declaration.getUsedConstantsAsSet do
          pending := pending.push dependency
  logInfo m!"PASS Chapter 9 dependencies: {roots} roots, {audited} new declarations"
