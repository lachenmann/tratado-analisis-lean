import TratadoAnalisis.Cauchy.Chapter09Field
import TratadoAnalisis.Cauchy.InternalCauchy
import TratadoAnalisis.Abstract.AbsoluteValue

/-! §10.1. El máximo de una clase y su opuesto coincide con el valor absoluto
de §4.2.1 para las operaciones del capítulo 9. -/

namespace TratadoAnalisis.Cauchy.Chapter10Absolute

universe u

open Chapter09Field Chapter09Quotient Chapter09Order CauchyQuotient
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

theorem absoluteValue_iff (x a : CauchyQuotient.{u}) :
    AbstractCompleteness.AbsoluteValue.IsAbsoluteValue cauchyQuotientTA zero.val
      CauchyAdd CauchyLE x.val a.val ↔ x.IsAbsoluteValue a := by
  constructor
  · rintro ⟨n, ⟨_, hn, hsum, _⟩, _, hcase, hx, hnle⟩
    let y : CauchyQuotient := ⟨n, hn⟩
    have heq : zero = x.add y := Subtype.ext ((cauchyAddFunction_value_iff x y).mp hsum)
    have hy : y = x.neg := by
      have h := congrArg (fun z => x.neg.add z) heq
      rw [CauchyQuotient.add_zero, ← CauchyQuotient.add_assoc, CauchyQuotient.neg_add,
        CauchyQuotient.zero_add] at h
      exact h.symm
    have hnval : n = x.neg.val := congrArg Subtype.val hy
    rw [hnval] at hcase hnle
    exact ⟨hcase.imp Subtype.ext Subtype.ext, (cauchyOrder_iff x a).mp hx,
      (cauchyOrder_iff x.neg a).mp hnle⟩
  · rintro ⟨hcase, hx, hn⟩
    exact ⟨x.neg.val, ⟨x.property, x.neg.property,
      (cauchyAddFunction_value_iff x x.neg).mpr (congrArg Subtype.val x.add_neg.symm),
      (cauchyAddFunction_value_iff x.neg x).mpr (congrArg Subtype.val x.neg_add.symm)⟩,
      a.property, hcase.imp (congrArg Subtype.val) (congrArg Subtype.val),
      (cauchyOrder_iff x a).mpr hx, (cauchyOrder_iff x.neg a).mpr hn⟩

def absoluteValueFunction : ZFSet.{u} :=
  functionOfRelation cauchyQuotientTA cauchyQuotientTA
    (AbstractCompleteness.AbsoluteValue.IsAbsoluteValue cauchyQuotientTA zero.val CauchyAdd CauchyLE)

theorem absoluteValueFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple cauchyQuotientTA cauchyQuotientTA absoluteValueFunction.{u} := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  unfold absoluteValueFunction
  apply functionOfRelation_mem
  intro x hx
  let t : CauchyQuotient := ⟨x, hx⟩
  obtain ⟨a, ha, unique⟩ := absoluteValue_exists_unique em t
  refine ⟨a.val, ⟨a.property, (absoluteValue_iff t a).mpr ha⟩, ?_⟩
  rintro b ⟨hb, hab⟩
  exact congrArg Subtype.val (unique ⟨b, hb⟩ ((absoluteValue_iff t ⟨b, hb⟩).mp hab))

theorem absoluteValueFunction_value_iff (x a : CauchyQuotient.{u}) :
    FunctionValue cauchyQuotientTA cauchyQuotientTA absoluteValueFunction x.val a.val ↔
      x.IsAbsoluteValue a := by
  unfold absoluteValueFunction
  rw [functionOfRelation_value_iff, absoluteValue_iff x a]
  exact ⟨fun h => h.2.2, fun ha => ⟨x.property, a.property, ha⟩⟩

end TratadoAnalisis.Cauchy.Chapter10Absolute
