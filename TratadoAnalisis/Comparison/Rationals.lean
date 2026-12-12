import TratadoAnalisis.Comparison.Descent
import TratadoAnalisis.Dedekind.Chapter07CutPosition
import TratadoAnalisis.Dedekind.Unit

/-! §11.8. La compatibilidad con ℚ usa solo la traza y las dos incrustaciones. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.Chapter09Field Dedekind.Definition Dedekind.Unit
open Dedekind.Chapter05Embedding Dedekind.Chapter07CutPosition Dedekind.EmbeddingTriple
open Dedekind.RationalSection Foundations.FunctionComposition Foundations.FunctionSpace
open Rationals.Construction Rationals.Multiplicative

/-- 11.8.1. La traza de la clase constante es la sección inferior racional. -/
theorem phi_rational (em : ∀ p : Prop, p ∨ ¬p) {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    phi (rationalEmbedding q hq) = rationalSection q := by
  have hsec := TA_PRO_00080_rationalSection_mem hq
  have trace : ∀ r ∈ rationalsTA, r ∈ phi (rationalEmbedding q hq) ↔ r ∈ rationalSection q := by
    intro r hr
    have hv := dedekindEmbedding_value_iff.mpr ⟨hr, rfl⟩
    have hw := dedekindEmbedding_value_iff.mpr ⟨hq, rfl⟩
    exact (mem_phi_iff _ hr).trans (((rationalEmbedding_lt_iff em r q hr hq).symm.trans
      (dedekindEmbedding_lt_iff hv hw)).trans (cut_mem_iff_dedekindEmbedding_lt em hsec hv).symm)
  apply ZFSet.ext
  intro r
  exact ⟨fun h => (trace r (phi_subset _ h)).mp h,
    fun h => (trace r (TA_DEF_00081_mem_rationalSection_iff.mp h).1).mpr h⟩

theorem phi_compose_rationalEmbedding (em : ∀ p : Prop, p ∨ ¬p) :
    composeTriple rationalsTA cauchyQuotientTA dedekindCutsTA phiFunction.{u}
      rationalEmbeddingFunction = dedekindEmbeddingFunction := by
  have hf := phiFunction_isFunction.{u} em
  have hc := composeTriple_isFunction rationalEmbeddingFunction_injective.1 hf
  apply (function_eq_iff_values (TA_PRO_00014_mem_functionSpace_iff.mpr hc)
    (TA_PRO_00014_mem_functionSpace_iff.mpr TA_DEF_00084_embeddingFunction_isTriple)).mpr
  intro q hq α β hα hβ
  obtain ⟨x, _, hx, hv⟩ := (composeTriple_value_iff hq hf).mp hα
  obtain ⟨_, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hx
  exact ((phiFunction_value_iff em (rationalEmbedding q hq)).mp hv).trans
    ((phi_rational em hq).trans (dedekindEmbedding_value_iff.mp hβ).2.symm)

theorem phi_one (em : ∀ p : Prop, p ∨ ¬p) :
    phi (1 : CauchyQuotient.{u}) = dedOne :=
  phi_rational em ratOne_mem_rationalsTA

end TratadoAnalisis.Comparison
