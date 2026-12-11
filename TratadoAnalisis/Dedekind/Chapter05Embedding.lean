import TratadoAnalisis.Dedekind.EmbeddingTriple
import TratadoAnalisis.Foundations.FunctionImage
import TratadoAnalisis.Foundations.FunctionInverse

/-! La incrustación de órdenes del capítulo 5, evaluada en su triple conjuntista. -/

namespace TratadoAnalisis.Dedekind.Chapter05Embedding

universe u

open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.Embedding
open TratadoAnalisis.Dedekind.EmbeddingTriple
open TratadoAnalisis.Dedekind.Order
open TratadoAnalisis.Dedekind.RationalSection
open TratadoAnalisis.Foundations.FunctionImage
open TratadoAnalisis.Foundations.FunctionInverse (InjectiveTriple)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue functionValue_iff_graph)
open TratadoAnalisis.Foundations.UnaryQuotient (SurjectiveTriple)
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.OrderDefinition (RatLE)
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

/-- El valor de la aplicación canónica es la sección inferior del racional. -/
theorem dedekindEmbedding_value_iff {q α : ZFSet.{u}} :
    FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q α ↔
      q ∈ rationalsTA ∧ α = rationalSection q := by
  unfold dedekindEmbeddingFunction
  rw [functionValue_iff_graph rfl, TA_DEF_00084_mem_embeddingGraph_iff]
  constructor
  · rintro ⟨hq, _, hα⟩
    exact ⟨hq, hα⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨hq, TA_PRO_00080_rationalSection_mem hq, rfl⟩

/-- La evaluación de un mismo valor del triple fuerza la igualdad de entradas. -/
theorem dedekindEmbedding_injective :
    InjectiveTriple (rationalsTA : ZFSet.{u}) dedekindCutsTA dedekindEmbeddingFunction := by
  refine ⟨TA_DEF_00084_embeddingFunction_isTriple, ?_⟩
  intro p q α hp hq
  obtain ⟨hpQ, hpα⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, hqα⟩ := dedekindEmbedding_value_iff.mp hq
  exact TA_COR_00016_rationalSection_injective hpQ hqQ (hpα.symm.trans hqα)

/-- Preservación y reflexión del orden débil en los valores del triple. -/
theorem dedekindEmbedding_le_iff {p q α β : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β) :
    RatLE p q ↔ DedLE α β := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, rfl⟩ := dedekindEmbedding_value_iff.mp hq
  exact (TA_PRO_00083_ratLE_iff_sections_subset hpQ hqQ).trans
    (TA_DEF_00083_dedLE_iff_subset (TA_PRO_00080_rationalSection_mem hpQ)
      (TA_PRO_00080_rationalSection_mem hqQ)).symm

/-- Preservación y reflexión del orden estricto en los valores del mismo triple. -/
theorem dedekindEmbedding_lt_iff {p q α β : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β) :
    RatLT p q ↔ DedLT α β := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, rfl⟩ := dedekindEmbedding_value_iff.mp hq
  exact TA_COR_00016_ratLT_iff_sections_dedLT hpQ hqQ

/-- La copia racional es la imagen conjuntista del dominio completo. -/
def dedekindEmbeddingImage : ZFSet.{u} :=
  functionImage rationalsTA dedekindCutsTA dedekindEmbeddingFunction rationalsTA

theorem mem_dedekindEmbedding_image_iff {α : ZFSet.{u}} :
    α ∈ dedekindEmbeddingImage ↔ ∃ q ∈ rationalsTA, α = rationalSection q := by
  constructor
  · intro hα
    obtain ⟨_, q, hq, hv⟩ := mem_functionImage_iff.mp hα
    exact ⟨q, hq, (dedekindEmbedding_value_iff.mp hv).2⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_functionImage_iff.mpr
      ⟨TA_PRO_00080_rationalSection_mem hq, q, hq, dedekindEmbedding_value_iff.mpr ⟨hq, rfl⟩⟩

/-- La cortadura cuadrática es un testigo explícito fuera de la copia racional. -/
theorem alphaTwo_outside_dedekindEmbedding_image :
    (alphaTwoCut : ZFSet.{u}) ∈ dedekindCutsTA ∧
      (alphaTwoCut : ZFSet.{u}) ∉ dedekindEmbeddingImage := by
  obtain ⟨hcut, hout⟩ := TA_COR_00017_alphaTwo_outside_embedding_image.{u}
  refine ⟨hcut, fun h => ?_⟩
  obtain ⟨_, q, hq, hv⟩ := mem_functionImage_iff.mp h
  exact hout ⟨q, hq, (functionValue_iff_graph rfl).mp hv⟩

theorem dedekindEmbedding_not_surjective :
    ¬ SurjectiveTriple (rationalsTA : ZFSet.{u}) dedekindCutsTA dedekindEmbeddingFunction := by
  intro h
  obtain ⟨hcut, hout⟩ := alphaTwo_outside_dedekindEmbedding_image.{u}
  obtain ⟨q, hq, hv⟩ := h.2 alphaTwoCut hcut
  exact hout (mem_functionImage_iff.mpr ⟨hcut, q, hq, hv⟩)

theorem dedekindEmbedding_image_proper_subset :
    (dedekindEmbeddingImage : ZFSet.{u}) ⊂ dedekindCutsTA := by
  refine ⟨fun _ h => (mem_functionImage_iff.mp h).1, fun h => ?_⟩
  obtain ⟨hcut, hout⟩ := alphaTwo_outside_dedekindEmbedding_image.{u}
  exact hout (h hcut)

end TratadoAnalisis.Dedekind.Chapter05Embedding
