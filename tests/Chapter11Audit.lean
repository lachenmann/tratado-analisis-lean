import Lean
import TratadoAnalisis.Comparison.Isomorphism

/-! Capítulo 11. Los dos portadores, los valores y las igualdades de triples. -/

universe u
open TratadoAnalisis TratadoAnalisis.Comparison
open AbstractCompleteness.Chapter04Completion
open Cauchy Cauchy.CauchySequences Cauchy.Chapter09Field Cauchy.Chapter09Order
open Cauchy.Chapter09Quotient Cauchy.Chapter10Completion
open Dedekind.Addition Dedekind.Definition Dedekind.EmbeddingTriple Dedekind.Field
open Dedekind.Unit Dedekind.Chapter07Completion
open Foundations.FunctionSpace Foundations.FunctionComposition Foundations.FunctionInverse
open Foundations.FunctionTriple Rationals.Construction

#check lower_of_bounded
#check margin_necessary
#check lowerFunction_isFunction
#check lower_congr
#check cauchyProjection_eq_quotientProjection
#check phiFunction_existsUnique
#check eq_phiFunction_iff
#check phi_add
#check phi_zero
#check phi_neg
#check phi_positiveMul
#check phi_mul_value
#check phi_proper_subset_iff
#check phi_le_iff
#check phi_eq_iff
#check leastBoundaryIndex_existsUnique
#check selD_nonpositive
#check selD_correct
#check seqD_boundary
#check seqDRestricted_iff_seqDFunction
#check cut_subset_lower_seqD
#check lower_seqD_subset_cut
#check phiFunction_bijective
#check phi_rational
#check phi_one
#check isomorphism_iff_surjective
#check phiInverse_existsUnique
#check phiInverse_value_iff

example (a : RationalCauchySequence.{u}) :
    FunctionValue cauchyQuotientTA dedekindCutsTA phiFunction (cauchyClass a) (lower a.val) :=
  phiFunction_ofSequence a

section
variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (a : RationalCauchySequence.{u}) {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    q ∈ lower a.val ↔ (rationalEmbedding q hq).lt (CauchyQuotient.ofSequence a) :=
  mem_lower_iff em a hq

example {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    seqD α ∈ cauchySequences ∧ lower (seqD α) = α :=
  ⟨seqD_mem_cauchySequences em hα, lower_seqD_eq em hα⟩

example : phiInverse.{u} em =
    composeTriple dedekindCutsTA cauchySequences cauchyQuotientTA cauchyProjection seqDRestricted :=
  phiInverse_eq_compose em

example : composeTriple cauchyQuotientTA dedekindCutsTA cauchyQuotientTA (phiInverse.{u} em)
    phiFunction = identityTriple cauchyQuotientTA :=
  (phiInverse_isTwoSided em).2.1

example : composeTriple dedekindCutsTA cauchyQuotientTA dedekindCutsTA phiFunction
    (phiInverse.{u} em) = identityTriple dedekindCutsTA :=
  (phiInverse_isTwoSided em).2.2
end

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion cauchyQuotientTA.{u} CauchyQuotient.zero.val
      CauchyQuotient.one.val CauchyAdd CauchyMul CauchyLE rationalEmbeddingFunction ∧
    IsRationalOrderedCompletion dedekindCutsTA.{u} dedZero dedOne
      CutAdd CutMul DedLE dedekindEmbeddingFunction ∧
    IsOrderedFieldIsomorphismTriple cauchyQuotientTA.{u} dedekindCutsTA
      CauchyQuotient.zero.val CauchyQuotient.one.val dedZero dedOne
      CauchyAdd CauchyMul CutAdd CutMul CauchyLE DedLE phiFunction ∧
    composeTriple rationalsTA cauchyQuotientTA dedekindCutsTA phiFunction.{u}
      rationalEmbeddingFunction = dedekindEmbeddingFunction :=
  canonical_isomorphism em

/- Se inspecciona cada constante de los módulos, incluso las privadas y generadas.
   La segunda pasada parte exclusivamente del teorema final. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Bounds", "Lower", "Trace", "Descent", "Addition", "Positive",
    "Multiplication", "Order", "Rationals", "BoundarySelector", "Surjectivity", "Isomorphism"]
  let declarations := env.constants.toList.map Prod.fst
  let mut roots : Array Name := #[]
  for chapter in modules do
    let some idx := env.getModuleIdx? ("TratadoAnalisis.Comparison." ++ chapter).toName
      | throwError "Missing {chapter}"
    let names := declarations.filter fun name => env.getModuleIdxFor? name == some idx
    if names.isEmpty then throwError "No declarations in {chapter}"
    for name in names.toArray.qsort Name.lt do
      for axiomName in ← collectAxioms name do
        unless #[`propext, `Quot.sound].contains axiomName do
          throwError "{name} uses {axiomName}"
      elabCommand (← `(#print axioms $(mkIdent name)))
      roots := roots.push name
  for group in #[roots, #[``canonical_isomorphism]] do
    let mut pending := group
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      if !visited.contains name then
        visited := visited.insert name
        let some idx := env.getModuleIdxFor? name | continue
        let owner := env.header.moduleNames[idx.toNat]!.toString
        if owner.startsWith "Mathlib.Data.Real." || name == `Real || name.toString.startsWith "Real." ||
            owner.startsWith "TratadoAnalisis.Bridges." || owner.startsWith "TratadoAnalisis.Chapter12" then
          throwError "Chapter 11 uses {name} from {owner}"
        if owner.startsWith "TratadoAnalisis." then
          let some declaration := env.find? name | throwError "Cannot inspect {name}"
          for dependency in declaration.getUsedConstantsAsSet do
            pending := pending.push dependency
    if group.size == 1 then
      for required in #[``dedekind_rational_ordered_completion, ``cauchy_rational_ordered_completion,
          ``phiFunction_isomorphism, ``phi_compose_rationalEmbedding, ``phiFunction_surjective,
          ``lower_seqD_eq, ``phi_mul, ``phi_add] do
        unless visited.contains required do throwError "Missing dependency {required}"
  logInfo m!"PASS Chapter 11 dependencies: {roots.size} roots"
