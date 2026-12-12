import TratadoAnalisis.Comparison.Bounds
import TratadoAnalisis.Cauchy.RationalEmbedding
import TratadoAnalisis.Cauchy.Chapter09Tails

/-! §§11.1–11.2. El margen distingue la desigualdad estricta de la
mera desigualdad de los términos en una cola. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.CauchyQuotient Cauchy.CauchySequences Cauchy.RationalSequences
open Cauchy.SequenceOperations Cauchy.RationalConvergence Cauchy.Chapter09NullSequences
open Naturals.Foundational Naturals.ArithmeticBridge Integers.Order
open Rationals.Construction Rationals.Additive Rationals.TotalOrder Rationals.Algebra
open Dedekind.Definition
open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.RelationalFunctions

theorem mem_lower_iff_margin (a : RationalCauchySequence.{u}) {q : ZFSet.{u}}
    (hq : q ∈ rationalsTA) :
    q ∈ lower a.val ↔ EventualStrictMargin (RationalCauchySequence.constant q hq) a := by
  constructor
  · intro h
    obtain ⟨_, d, hd, hp, N, hN, tail⟩ := ZFSet.mem_sep.mp h
    refine ⟨d, hd, hp, N, hN, ?_⟩
    intro n hn hle x y s hx hy hs
    rw [(constantSequence_value_iff hq hn).mp hx] at hs
    exact tail n hn hle y s hy hs
  · rintro ⟨d, hd, hp, N, hN, tail⟩
    refine ZFSet.mem_sep.mpr ⟨hq, d, hd, hp, N, hN, ?_⟩
    intro n hn hle y s hy hs
    exact tail n hn hle q y s ((constantSequence_value_iff hq hn).mpr rfl) hy hs

/-- 11.1.2. Solo el paso del orden estricto al margen necesita em. -/
theorem mem_lower_iff (em : ∀ p : Prop, p ∨ ¬p) (a : RationalCauchySequence.{u})
    {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    q ∈ lower a.val ↔ (rationalEmbedding q hq).lt (ofSequence a) :=
  (mem_lower_iff_margin a hq).trans (ofSequence_lt_iff_eventualStrictMargin em).symm

/-- Predicado que se obtendría al omitir el margen. -/
def BelowEventually (q a : ZFSet.{u}) : Prop :=
  ∃ N ∈ omegaTA, ∀ n ∈ omegaTA, NatLETA N n →
    ∀ y, SequenceValue a n y → RatLT q y

/-- Las anchuras positivas de §8.7 y la sucesión cero son equivalentes,
pero el cero está eventualmente por debajo de una sola de ellas. -/
theorem margin_necessary :
    ∃ a b : RationalCauchySequence.{u}, CauchyEquivalent a b ∧
      BelowEventually ratZero a.val ∧ ¬ BelowEventually ratZero b.val ∧ ratZero ∉ lower a.val := by
  obtain ⟨hnull, hp⟩ := Chapter09Tails.bisectWidths_positive_null.{u}
  let a : RationalCauchySequence.{u} := ⟨_, nullSequences_subset hnull⟩
  let b : RationalCauchySequence.{u} := RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA
  have he : ofSequence a = ofSequence b := (ofSequence_eq_zero_iff_mem_nullSequences a).mpr hnull
  refine ⟨a, b, ofSequence_eq_iff.mp he,
    ⟨_, natEncode_mem_omegaTA 0, fun n hn _ => hp n hn⟩, ?_, ?_⟩
  · rintro ⟨N, hN, ht⟩
    exact (ht N hN (natLE_refl_local hN) ratZero
      ((constantSequence_value_iff ratZero_mem_rationalsTA hN).mpr rfl)).2 rfl
  · intro h
    exact (ofSequence_lt_of_eventualStrictMargin
      ((mem_lower_iff_margin a ratZero_mem_rationalsTA).mp h)).2 he.symm

/-- 11.1.4. Triple Λ sobre los representantes. -/
def lowerFunction : ZFSet.{u} :=
  functionOfRelation cauchySequences dedekindCutsTA (fun a y => y = lower a)

theorem lowerFunction_isFunction :
    IsFunctionTriple cauchySequences dedekindCutsTA lowerFunction.{u} :=
  ⟨_, rfl, mapGraph_isFunc (f := lower) (fun a ha => lower_mem ⟨a, ha⟩)⟩

theorem lowerFunction_value_iff
    (a : RationalCauchySequence.{u}) {y : ZFSet.{u}} :
    FunctionValue cauchySequences dedekindCutsTA lowerFunction a.val y ↔ y = lower a.val := by
  unfold lowerFunction
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨a.property, h.symm ▸ lower_mem a, h⟩⟩

end TratadoAnalisis.Comparison
