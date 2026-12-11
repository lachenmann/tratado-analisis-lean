import TratadoAnalisis.Abstract.Chapter04Completion
import TratadoAnalisis.Dedekind.Chapter05Embedding
import TratadoAnalisis.Dedekind.EmbeddingField

/-! Las leyes de la copia racional sobre el triple conjuntista del capítulo 5. -/

namespace TratadoAnalisis.Dedekind.Chapter06Embedding

universe u

open TratadoAnalisis.AbstractCompleteness.Chapter04Completion
open TratadoAnalisis.Dedekind.Addition (dedZero)
open TratadoAnalisis.Dedekind.Chapter05Embedding
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.Division
open TratadoAnalisis.Dedekind.EmbeddingField
open TratadoAnalisis.Dedekind.EmbeddingTriple
open TratadoAnalisis.Dedekind.Field
open TratadoAnalisis.Dedekind.Inverse
open TratadoAnalisis.Dedekind.Nonzero
open TratadoAnalisis.Dedekind.RationalSection (TA_PRO_00080_rationalSection_mem)
open TratadoAnalisis.Dedekind.Unit
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational)
open TratadoAnalisis.Rationals.Additive (ratZero)
open TratadoAnalisis.Rationals.Algebra (RatAdd RatMul)
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Division (RatDiv)
open TratadoAnalisis.Rationals.Field (RatInv mem_ratInvGraph mem_ratNonzeroTA_iff)
open TratadoAnalisis.Rationals.Multiplicative (ratOne)
open TratadoAnalisis.Rationals.OrderDefinition (RatLE)

/-- §6.8.15. Las leyes de la incrustación del capítulo 5 se expresan por sus valores. -/
theorem dedekindEmbedding_orderedFieldTriple (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderedFieldEmbeddingTriple (rationalsTA : ZFSet.{u}) dedekindCutsTA
      ratZero ratOne dedZero dedOne RatAdd RatMul CutAdd CutMul RatLE DedLE
      dedekindEmbeddingFunction :=
  orderedFieldEmbeddingTriple_of_existing (TA_COR_00023_orderedField_embedding em)

/-- §6.8.16. La imagen del inverso racional es un valor del triple de inversos. -/
theorem dedekindEmbedding_preserves_inv (em : ∀ p : Prop, p ∨ ¬p)
    {p pInv α αInv : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hpInv : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction pInv αInv)
    (hi : RatInv p pInv) :
    FunctionValue nonzeroCutsTA nonzeroCutsTA dedInvFunction α αInv := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hpInvQ, rfl⟩ := dedekindEmbedding_value_iff.mp hpInv
  obtain ⟨hpNZ, hpInvNZ, _⟩ := mem_ratInvGraph.mp hi
  have hp0 := (mem_ratNonzeroTA_iff.mp hpNZ).2
  have hpInv0 := (mem_ratNonzeroTA_iff.mp hpInvNZ).2
  exact (functionValue_iff_graph rfl).mpr (mem_dedInvGraph_iff.mpr
    ⟨rationalSection_nonzero hpQ hp0, rationalSection_nonzero hpInvQ hpInv0,
      TA_COR_00024_rationalSection_inv em hpQ hp0 hi⟩)

/-- La división se transporta al grafo de la operación derivada con divisor no nulo. -/
theorem dedekindEmbedding_preserves_div (em : ∀ p : Prop, p ∨ ¬p)
    {p q d α β δ : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β)
    (hd : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction d δ)
    (hdiv : RatDiv p q d) :
    FunctionValue (cartesianProductFoundational dedekindCutsTA nonzeroCutsTA)
      dedekindCutsTA dedDivFunction (ZFSet.pair α β) δ := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, rfl⟩ := dedekindEmbedding_value_iff.mp hq
  obtain ⟨hdQ, rfl⟩ := dedekindEmbedding_value_iff.mp hd
  obtain ⟨iq, hi, hm⟩ := hdiv
  have hq0 := (mem_ratNonzeroTA_iff.mp (mem_ratInvGraph.mp hi).1).2
  exact (functionValue_iff_graph rfl).mpr (mem_dedDivGraph_iff.mpr
    ⟨TA_PRO_00080_rationalSection_mem hpQ, rationalSection_nonzero hqQ hq0,
      TA_PRO_00080_rationalSection_mem hdQ,
      rationalSection_div em hpQ hqQ hq0 ⟨iq, hi, hm⟩⟩)

end TratadoAnalisis.Dedekind.Chapter06Embedding
