import TratadoAnalisis.Comparison.Trace
import TratadoAnalisis.Cauchy.Chapter09Quotient

/-! §11.3. Descenso por el principio de definición sobre clases de §0.6.15. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.CauchyQuotient Cauchy.CauchySequences
open Cauchy.Chapter09NullSequences Cauchy.Chapter09Quotient
open Dedekind.Definition
open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.FunctionComposition
open Foundations.BinaryQuotient Foundations.UnaryQuotient Foundations.SetRelations

theorem cauchyProjection_eq_quotientProjection :
    cauchyProjection.{u} = quotientProjection cauchySequences (Relates cauchyEquivalenceRelation) := by
  have hp := cauchyProjection_surjective.{u}.1
  have hq := quotientProjection_isFunction cauchySequences.{u} (Relates cauchyEquivalenceRelation)
  rw [← cauchyQuotientTA_eq_quotientSet] at hq
  apply (function_eq_iff_values (TA_PRO_00014_mem_functionSpace_iff.mpr hp)
    (TA_PRO_00014_mem_functionSpace_iff.mpr hq)).mpr
  intro a ha x y hx hy
  rw [cauchyQuotientTA_eq_quotientSet] at hy
  exact ((cauchyProjection_value_iff ⟨a, ha⟩).mp hx).trans
    ((cauchyClass_eq_classOf ⟨a, ha⟩).trans (quotientProjection_value_iff.mp hy).2.symm)

theorem cauchyEquivalenceOn :
    EquivalenceOn cauchySequences.{u} (Relates cauchyEquivalenceRelation) :=
  (isEquivalenceRelation_iff_equivalenceOn cauchyEquivalenceRelation_isEquivalenceRelation.1).mp
    cauchyEquivalenceRelation_isEquivalenceRelation

theorem lowerFunction_respects (em : ∀ p : Prop, p ∨ ¬p) :
    RespectsUnaryQuotient cauchySequences.{u} dedekindCutsTA
      (Relates cauchyEquivalenceRelation) lowerFunction := by
  intro a b x y hab hx hy
  have ha := (Foundations.RelationalFunctions.functionOfRelation_value_iff.mp hx).1
  have hb := (Foundations.RelationalFunctions.functionOfRelation_value_iff.mp hy).1
  exact ((lowerFunction_value_iff ⟨a, ha⟩).mp hx).trans
    ((lower_congr em ((relates_cauchyEquivalenceRelation_iff ⟨a, ha⟩ ⟨b, hb⟩).mp hab)).trans
      ((lowerFunction_value_iff ⟨b, hb⟩).mp hy).symm)

/-- 11.3.1. El triple inducido se construye sin elegir representantes. -/
def phiFunction : ZFSet.{u} :=
  unaryQuotientLift cauchySequences dedekindCutsTA (Relates cauchyEquivalenceRelation) lowerFunction

theorem phiFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple cauchyQuotientTA dedekindCutsTA phiFunction.{u} := by
  rw [cauchyQuotientTA_eq_quotientSet]
  exact unaryQuotientLift_isFunction cauchyEquivalenceOn lowerFunction_isFunction
    (lowerFunction_respects em)

theorem phiFunction_ofSequence (a : RationalCauchySequence.{u}) :
    FunctionValue cauchyQuotientTA dedekindCutsTA phiFunction (cauchyClass a) (lower a.val) := by
  rw [cauchyQuotientTA_eq_quotientSet]
  exact (unaryQuotientLift_value_iff lowerFunction_isFunction).mpr
    ⟨a.val, a.property, cauchyClass_eq_classOf a, (lowerFunction_value_iff a).mpr rfl⟩

/-- 11.4.1. La evaluación del triple descendido es la traza racional de la clase. -/
theorem phiFunction_value_iff (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) {y : ZFSet.{u}} :
    FunctionValue cauchyQuotientTA dedekindCutsTA phiFunction x.val y ↔ y = phi x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  rw [phi_ofSequence em a]
  exact ⟨fun h => functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr
    (phiFunction_isFunction em)) (ofSequence a).property h (phiFunction_ofSequence a),
    fun h => h.symm ▸ phiFunction_ofSequence a⟩

theorem phiFunction_factor (em : ∀ p : Prop, p ∨ ¬p) :
    composeTriple cauchySequences cauchyQuotientTA dedekindCutsTA
      phiFunction.{u} cauchyProjection = lowerFunction := by
  have hf := phiFunction_isFunction.{u} em
  rw [cauchyQuotientTA_eq_quotientSet] at hf
  rw [cauchyProjection_eq_quotientProjection, cauchyQuotientTA_eq_quotientSet]
  apply (quotient_factor_iff_values lowerFunction_isFunction hf).mpr
  intro a ha y hy
  have hv := phiFunction_ofSequence ⟨a, ha⟩
  rw [cauchyQuotientTA_eq_quotientSet, cauchyClass_eq_classOf] at hv
  rw [(lowerFunction_value_iff ⟨a, ha⟩).mp hy]
  exact hv

theorem phiFunction_existsUnique (em : ∀ p : Prop, p ∨ ¬p) :
    ∃! ψ : ZFSet.{u}, IsFunctionTriple cauchyQuotientTA dedekindCutsTA ψ ∧
      composeTriple cauchySequences cauchyQuotientTA dedekindCutsTA ψ cauchyProjection =
        lowerFunction := by
  rw [cauchyProjection_eq_quotientProjection, cauchyQuotientTA_eq_quotientSet]
  exact TA_THM_00005_unary_quotient _ _ _ _ cauchyEquivalenceOn
    lowerFunction_isFunction (lowerFunction_respects em)

/-- 11.3.2. Caracterización extensional para cualquier triple candidato. -/
theorem eq_phiFunction_iff (em : ∀ p : Prop, p ∨ ¬p) {ψ : ZFSet.{u}}
    (hψ : IsFunctionTriple cauchyQuotientTA dedekindCutsTA ψ) :
    ψ = phiFunction ↔ ∀ a : RationalCauchySequence.{u},
      FunctionValue cauchyQuotientTA dedekindCutsTA ψ (cauchyClass a) (lower a.val) := by
  constructor
  · rintro rfl
    exact phiFunction_ofSequence
  · intro h
    refine (phiFunction_existsUnique em).unique ⟨hψ, ?_⟩
      ⟨phiFunction_isFunction em, phiFunction_factor em⟩
    rw [cauchyQuotientTA_eq_quotientSet] at hψ
    rw [cauchyProjection_eq_quotientProjection, cauchyQuotientTA_eq_quotientSet]
    apply (quotient_factor_iff_values lowerFunction_isFunction hψ).mpr
    intro a ha y hy
    have hv := h ⟨a, ha⟩
    rw [cauchyQuotientTA_eq_quotientSet, cauchyClass_eq_classOf] at hv
    rw [(lowerFunction_value_iff ⟨a, ha⟩).mp hy]
    exact hv

end TratadoAnalisis.Comparison
