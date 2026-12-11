import Lean
import TratadoAnalisis.Dedekind.Chapter06Additive
import TratadoAnalisis.Dedekind.Chapter06Embedding
import TratadoAnalisis.Dedekind.Chapter06Multiplicative
import TratadoAnalisis.Chapter7_0010.Chapter6Corollaries0010

/-! Auditoría de evaluaciones canónicas y dependencias del capítulo 6. -/

universe u

open TratadoAnalisis.AbstractCompleteness.Chapter04Completion
open TratadoAnalisis.Dedekind.Addition
open TratadoAnalisis.Dedekind.AdditiveGroup
open TratadoAnalisis.Dedekind.Boundary
open TratadoAnalisis.Dedekind.Chapter06Additive
open TratadoAnalisis.Dedekind.Chapter06Embedding
open TratadoAnalisis.Dedekind.Chapter06Multiplicative
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.Division
open TratadoAnalisis.Dedekind.EmbeddingTriple
open TratadoAnalisis.Dedekind.Field
open TratadoAnalisis.Dedekind.Inverse
open TratadoAnalisis.Dedekind.Multiplication
open TratadoAnalisis.Dedekind.Negation
open TratadoAnalisis.Dedekind.Nonzero
open TratadoAnalisis.Dedekind.PositiveMultiplication
open TratadoAnalisis.Dedekind.Positivity
open TratadoAnalisis.Dedekind.Signs
open TratadoAnalisis.Dedekind.Unit
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational)
open TratadoAnalisis.Rationals.Additive (ratZero)
open TratadoAnalisis.Rationals.Algebra (RatAdd RatMul)
open TratadoAnalisis.Rationals.Construction (rationalsTA)
open TratadoAnalisis.Rationals.Division (RatDiv)
open TratadoAnalisis.Rationals.Field (RatInv)
open TratadoAnalisis.Rationals.Multiplicative (ratOne)
open TratadoAnalisis.Rationals.OrderDefinition (RatLE)
open TratadoAnalisis.Rationals.Signs (RatSub)
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

example (em : ∀ p : Prop, p ∨ ¬p) {α h : ZFSet.{u}} (hα : α ∈ dedekindCutsTA)
    (hh : h ∈ rationalsTA) (h0h : RatLT ratZero h) :
    ∃ a ∈ α, ∃ b, RatAdd a h b ∧ b ∉ α :=
  TA_LEM_00022_boundary_approximation em hα hh h0h

example {p q r α β γ : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β)
    (hr : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction r γ)
    (hsub : RatSub p q r) :
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedSubFunction (ZFSet.pair α β) γ :=
  (dedekindEmbedding_sub_value_iff hp hq hsub).mp hr

/-- Las ecuaciones por signo se leen en un único grafo. Los casos explícitos no usan `em`. -/
example {α β γ : ZFSet.{u}}
    (hv : FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedMulFunction (ZFSet.pair α β) γ) :
    ((α = dedZero ∨ β = dedZero) → γ = dedZero) ∧
    (IsPositiveCut α → IsPositiveCut β → γ = dedPositiveMul α β) ∧
    (IsNegativeCut α → IsNegativeCut β → γ = dedPositiveMul (dedNeg α) (dedNeg β)) ∧
    (IsPositiveCut α → IsNegativeCut β → γ = dedNeg (dedPositiveMul α (dedNeg β))) ∧
    (IsNegativeCut α → IsPositiveCut β → γ = dedNeg (dedPositiveMul (dedNeg α) β)) := by
  have h := (dedMul_value_iff.mp hv).2.2.2
  exact ⟨fun hz => h.trans (TA_DEF_00096_of_zero hz),
    fun ha hb => h.trans (TA_DEF_00096_of_pos_pos ha hb),
    fun ha hb => h.trans (TA_DEF_00096_of_neg_neg ha hb),
    fun ha hb => h.trans (TA_DEF_00096_of_pos_neg ha hb),
    fun ha hb => h.trans (TA_DEF_00096_of_neg_pos ha hb)⟩

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderedFieldEmbeddingTriple (rationalsTA : ZFSet.{u}) dedekindCutsTA
      ratZero ratOne dedZero dedOne RatAdd RatMul CutAdd CutMul RatLE DedLE
      dedekindEmbeddingFunction :=
  dedekindEmbedding_orderedFieldTriple em

example (em : ∀ p : Prop, p ∨ ¬p) {p pi α β : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hpi : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction pi β)
    (hi : RatInv p pi) :
    α ∈ nonzeroCutsTA ∧ β ∈ nonzeroCutsTA ∧ β = dedInvValue α :=
  dedInv_value_iff.mp (dedekindEmbedding_preserves_inv em hp hpi hi)

example (em : ∀ p : Prop, p ∨ ¬p) {p q d α β δ : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β)
    (hd : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction d δ)
    (hdiv : RatDiv p q d) :
    β ∈ nonzeroCutsTA ∧ δ = dedDiv α β :=
  let h := dedDiv_value_iff.mp (dedekindEmbedding_preserves_div em hp hq hd hdiv)
  ⟨h.2.1, h.2.2.2⟩

/-- El cero está permitido como numerador. El grafo excluye un divisor nulo. -/
example {β : ZFSet.{u}} (hβ : β ∈ nonzeroCutsTA) :
    FunctionValue (cartesianProductFoundational dedekindCutsTA nonzeroCutsTA)
      dedekindCutsTA dedDivFunction (ZFSet.pair dedZero β) dedZero :=
  dedDiv_value_iff.mpr ⟨dedZero_mem, hβ, dedZero_mem, TA_DEF_00096_zero_left.symm⟩

example {α γ : ZFSet.{u}} :
    ¬ FunctionValue (cartesianProductFoundational dedekindCutsTA nonzeroCutsTA)
      dedekindCutsTA dedDivFunction (ZFSet.pair α dedZero) γ :=
  fun hv => zero_not_mem_nonzeroCuts (dedDiv_value_iff.mp hv).2.1

example {β : ZFSet.{u}} :
    ¬ FunctionValue nonzeroCutsTA nonzeroCutsTA dedInvFunction dedZero β :=
  fun hv => zero_not_mem_nonzeroCuts (dedInv_value_iff.mp hv).1

/- Inspecciona tipos y cuerpos de declaraciones, con independencia de los imports. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let boundary := ``TA_LEM_00022_boundary_approximation
  let arch := ``TratadoAnalisis.Rationals.Archimedean.TA_THM_00031_rational_archimedean
  let mut pending := #[boundary,
    ``TA_DEF_00086_dedAddFunction_isTriple, ``TA_PRO_00086_dedZero_neutral,
    ``TA_DEF_00089_dedNegFunction_isTriple, ``dedSubFunction_isTriple,
    ``dedekindEmbedding_add_value_iff, ``dedekindEmbedding_neg_value_iff,
    ``dedekindEmbedding_sub_value_iff,
    ``TratadoAnalisis.Chapter7_0010.TA_COR_00137_ded_neg_unique_0010,
    ``positivePart_ne_empty, ``positiveMul_value_iff, ``dedMul_value_iff,
    ``positiveInv_value_iff, ``dedInv_value_iff, ``dedDiv_value_iff,
    ``TratadoAnalisis.Dedekind.PositiveMultiplication.TA_PRO_00092_rationalSection_positiveMul,
    ``TratadoAnalisis.Dedekind.PositiveInverse.TA_PRO_00099_rationalSection_positiveInv,
    ``TratadoAnalisis.Dedekind.PositiveInverseLaw.TA_THM_00045_positive_inverse_law,
    ``TratadoAnalisis.Dedekind.TranslationOrder.TA_COR_00022_difference_positive_iff,
    ``dedekindEmbedding_orderedFieldTriple, ``dedekindEmbedding_preserves_inv,
    ``dedekindEmbedding_preserves_div,
    ``TratadoAnalisis.Chapter7_0010.TA_COR_00138_rational_division_0010]
  let mut visited : NameSet := {}
  let mut sawArch := false
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if !visited.contains n then
      visited := visited.insert n
      if n == ``Classical.choice || n == ``sorryAx then
        throwError "Chapter 6 arithmetic depends on {n}"
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      let forbidden := owner.startsWith "TratadoAnalisis.Cauchy." ||
        owner.startsWith "Mathlib.Data.Real." ||
        owner.startsWith "TratadoAnalisis.Dedekind.Completeness" ||
        owner.startsWith "TratadoAnalisis.Abstract.Completeness" ||
        (owner.startsWith "TratadoAnalisis.Chapter7_0010." &&
          owner != "TratadoAnalisis.Chapter7_0010.Chapter6Corollaries0010")
      if forbidden || n == `Real || n.toString.startsWith "Real." ||
          n.toString.contains "no_rational_supremum" then
        throwError "Chapter 6 uses a result outside the arithmetic construction: {n} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some c := env.find? n | throwError "Cannot inspect arithmetic declaration {n}"
        let used := c.getUsedConstantsAsSet
        if used.contains arch then
          if n != boundary then
            throwError "Unexpected direct use of rational Archimedean property in {n}"
          sawArch := true
        for dep in used do
          pending := pending.push dep
  unless sawArch do
    throwError "Chapter 6 audit did not locate the Archimedean step of the boundary proof"

#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedAdd_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedNeg_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedSub_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedekindEmbedding_add_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedekindEmbedding_zero_value
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedekindEmbedding_neg_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Additive.dedekindEmbedding_sub_value_iff

#print axioms TratadoAnalisis.Dedekind.Chapter06Embedding.dedekindEmbedding_orderedFieldTriple
#print axioms TratadoAnalisis.Dedekind.Chapter06Embedding.dedekindEmbedding_preserves_inv
#print axioms TratadoAnalisis.Dedekind.Chapter06Embedding.dedekindEmbedding_preserves_div

#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.positivePart_ne_empty
#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.positiveMul_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.dedMul_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.positiveInv_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.dedInv_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter06Multiplicative.dedDiv_value_iff
