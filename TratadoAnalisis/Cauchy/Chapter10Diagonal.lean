import TratadoAnalisis.Cauchy.SequentialCompleteness
import TratadoAnalisis.Cauchy.Chapter09Field

namespace TratadoAnalisis.Cauchy.Chapter10Diagonal

universe u

open Chapter09Field RationalSequences CauchySequences
open Naturals.Foundational Rationals.Construction
open Foundations.FunctionSpace Foundations.FunctionTriple
open Foundations.FunctionComposition Foundations.RelationalFunctions

/-- §10.3.4. El dominio contiene todas las sucesiones de clases. -/
def diagCFunction (em : ∀ p : Prop, p ∨ ¬p) : ZFSet.{u} :=
  functionOfRelation cauchyRealSequences rationalSequences fun s q => q = diagC em s

theorem diagCFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple cauchyRealSequences rationalSequences (diagCFunction.{u} em) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  exact fun s hs => ⟨diagC em s, ⟨diagC_mem em hs, rfl⟩, fun _ h => h.2⟩

theorem diagCFunction_value_iff (em : ∀ p : Prop, p ∨ ¬p)
    {s q : ZFSet.{u}} (hs : s ∈ cauchyRealSequences) :
    FunctionValue cauchyRealSequences rationalSequences (diagCFunction em) s q ↔
      q = diagC em s := by
  unfold diagCFunction
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hs, h.symm ▸ diagC_mem em hs, h⟩⟩

theorem diagCFunction_cauchy (em : ∀ p : Prop, p ∨ ¬p)
    {s q : ZFSet.{u}} (hs : IsCauchyInQuotient s)
    (hq : FunctionValue cauchyRealSequences rationalSequences (diagCFunction em) s q) :
    q ∈ cauchySequences :=
  ((diagCFunction_value_iff em hs.1).mp hq).symm ▸ diagC_mem_cauchySequences em hs

/-- §10.4.5. La composición usa el triple de la incrustación de §9.9. -/
theorem embeddedRationalSequence_eq_compose {q : ZFSet.{u}} (hq : q ∈ rationalSequences) :
    embeddedRationalSequence q =
      composeTriple omegaTA rationalsTA cauchyQuotientTA rationalEmbeddingFunction q := by
  have hi := rationalEmbeddingFunction_injective.{u}.1
  have hc := composeTriple_isFunction (TA_DEF_00105_mem_rationalSequences_iff.mp hq) hi
  have he := embeddedRationalSequence_mem hq
  apply (function_eq_iff_values he (TA_PRO_00014_mem_functionSpace_iff.mpr hc)).mpr
  intro n hn x y hx hy
  obtain ⟨r, hr, hqr, hir⟩ := (composeTriple_value_iff hn hi).mp hy
  obtain ⟨_, hy'⟩ := rationalEmbeddingFunction_value_iff.mp hir
  exact cauchyRealSequenceValue_unique he hn hx
    ((embeddedRationalSequence_value_iff hn).mpr ⟨r, hr, hqr, hy'⟩)

/-- Dominio de la función límite de §§10.4.6–8. -/
def internalCauchySequences : ZFSet.{u} :=
  ZFSet.sep IsCauchyInQuotient cauchyRealSequences

theorem mem_internalCauchySequences_iff {s : ZFSet.{u}} :
    s ∈ internalCauchySequences ↔ IsCauchyInQuotient s :=
  ⟨fun hs => (ZFSet.mem_sep.mp hs).2, fun hs => ZFSet.mem_sep.mpr ⟨hs.1, hs⟩⟩

/-- La relación de convergencia determina el grafo sin elegir representantes. -/
def limitFunction : ZFSet.{u} :=
  functionOfRelation internalCauchySequences cauchyQuotientTA fun s l =>
    ∃ hl : l ∈ cauchyQuotientTA, ConvergesInQuotient s ⟨l, hl⟩

theorem limitFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple internalCauchySequences cauchyQuotientTA limitFunction.{u} := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro s hs
  have hc := mem_internalCauchySequences_iff.mp hs
  have hl := (diagCClass em hc).property
  refine ⟨_, ⟨hl, hl, converges_to_diagCClass em hc⟩, ?_⟩
  rintro l ⟨_, h, hconv⟩
  exact congrArg Subtype.val (diagCClass_unique em hc hconv)

theorem limitFunction_value_iff {s : ZFSet.{u}} (hs : IsCauchyInQuotient s)
    (L : CauchyQuotient.{u}) :
    FunctionValue internalCauchySequences cauchyQuotientTA limitFunction s L.val ↔
      ConvergesInQuotient s L := by
  unfold limitFunction
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · exact fun h => ⟨mem_internalCauchySequences_iff.mpr hs, L.property, L.property, h⟩

theorem limitFunction_diagCClass (em : ∀ p : Prop, p ∨ ¬p)
    {s : ZFSet.{u}} (hs : IsCauchyInQuotient s) :
    FunctionValue internalCauchySequences cauchyQuotientTA limitFunction s
      (diagCClass em hs).val :=
  (limitFunction_value_iff hs _).mpr (converges_to_diagCClass em hs)

end TratadoAnalisis.Cauchy.Chapter10Diagonal
