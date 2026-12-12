import TratadoAnalisis.Cauchy.Archimedean
import TratadoAnalisis.Cauchy.Chapter09Field
import TratadoAnalisis.Abstract.Chapter04Field

namespace TratadoAnalisis.Cauchy.Chapter10Numerals

universe u

open Chapter09Quotient Chapter09Field Chapter09Order CauchyQuotient
open AbstractCompleteness.Manual0008 AbstractCompleteness.Chapter04Field
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Rationals.NatEmbedding Rationals.Construction
open Foundations.FunctionSpace

/-- §10.5.1. El numeral recursivo de §4.1.5 evaluado en un natural codificado. -/
theorem numeral_value (k : Nat) :
    FunctionValue omegaTA cauchyQuotientTA
      (canonicalNumeralTriple cauchyQuotientTA zero.val one.val CauchyAdd)
      (natEncode k) (natNumeral.{u} k).val := by
  apply canonicalNumeralTriple_value_iff_graph.mpr
  induction k with
  | zero => exact canonicalNumeralGraph_zero_manual _ _ _ _ zero.property
  | succ k ih =>
    have adds := (binaryLaws CauchyQuotient.add zero CauchyAdd
      cauchyAddFunction_value_iff CauchyQuotient.add_assoc CauchyQuotient.add_comm
      CauchyQuotient.add_zero).1
    exact canonicalNumeralGraph_succ_manual _ _ _ _ zero.property one.property adds
      (natEncode_mem_omegaTA k) ih (natNumeral k).property (natNumeral (k+1)).property
      ((cauchyAddFunction_value_iff (natNumeral k) one).mpr rfl)

/-- Los tres triples canónicos producen el mismo valor, sin tercero excluido. -/
theorem numeral_embedding {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    FunctionValue omegaTA rationalsTA natEmbeddingFunction n (natRational n) ∧
    ∃ y : ZFSet.{u}, FunctionValue omegaTA cauchyQuotientTA
      (canonicalNumeralTriple cauchyQuotientTA zero.val one.val CauchyAdd) n y ∧
      FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction (natRational n) y := by
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  exact ⟨(functionValue_iff_graph rfl).mpr (natRational_graph hn), _, numeral_value k,
    rationalEmbeddingFunction_value_iff.mpr
      ⟨natRational_mem hn, congrArg Subtype.val (rationalEmbedding_natNumeral k).symm⟩⟩

/-- §10.5.2. Arquimedianidad de §4.4 antes de cualquier argumento por supremos. -/
theorem archimedean_graph (em : ∀ p : Prop, p ∨ ¬p) :
    IsArchimedeanGraphEditorialManual cauchyQuotientTA.{u} zero.val one.val CauchyAdd CauchyLE := by
  intro x hx
  let a : CauchyQuotient := ⟨x, hx⟩
  obtain ⟨k, h⟩ := cauchy_archimedean em a
  exact ⟨natEncode k, natEncode_mem_omegaTA k, (natNumeral k).val,
    canonicalNumeralTriple_value_iff_graph.mp (numeral_value k),
    (cauchyOrder_iff a (natNumeral k)).mpr h.1, fun he => h.2 (Subtype.ext he)⟩

end TratadoAnalisis.Cauchy.Chapter10Numerals
