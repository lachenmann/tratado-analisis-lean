import TratadoAnalisis.Chapter7_0010.CutPosition0010
import TratadoAnalisis.Dedekind.Chapter05Embedding

/-! La posición de la copia racional, expresada mediante el triple canónico. -/

namespace TratadoAnalisis.Dedekind.Chapter07CutPosition

universe u

open TratadoAnalisis.Chapter7_0010 (TA_LEM_00028_cut_mem_iff_section_lt_0010)
open TratadoAnalisis.Dedekind.Chapter05Embedding (dedekindEmbedding_value_iff)
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.EmbeddingTriple (dedekindEmbeddingFunction)
open TratadoAnalisis.Dedekind.Order (DedLT)
open TratadoAnalisis.Dedekind.RationalSection
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Rationals.Construction (rationalsTA)

/-- La clausura inferior coloca la imagen de un miembro por debajo de la cortadura. -/
theorem dedekindEmbedding_lt_of_cut_mem {q σ α : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA)
    (hvalue : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q σ)
    (hmem : q ∈ α) : DedLT σ α := by
  obtain ⟨hq, rfl⟩ := dedekindEmbedding_value_iff.mp hvalue
  have hcut := TA_PRO_00079_mem_dedekindCuts_iff.mp hα
  refine ⟨⟨TA_PRO_00080_rationalSection_mem hq, hα, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨hrQ, hlt⟩ := TA_DEF_00081_mem_rationalSection_iff.mp hr
    exact hcut.2.2.2.1 q hmem r hrQ hlt
  · intro heq
    exact rationalSection_self_not_mem q (heq.symm ▸ hmem)

/-- §7.5.5. La recíproca extrae un testigo de la inclusión propia mediante `em`. -/
theorem cut_mem_iff_dedekindEmbedding_lt (em : ∀ p : Prop, p ∨ ¬p)
    {q σ α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA)
    (hvalue : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q σ) :
    q ∈ α ↔ DedLT σ α := by
  refine ⟨dedekindEmbedding_lt_of_cut_mem hα hvalue, ?_⟩
  obtain ⟨hq, rfl⟩ := dedekindEmbedding_value_iff.mp hvalue
  exact (TA_LEM_00028_cut_mem_iff_section_lt_0010 em α q hα hq).mpr

end TratadoAnalisis.Dedekind.Chapter07CutPosition
