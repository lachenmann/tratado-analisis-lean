import TratadoAnalisis.Cauchy.Chapter09NullSequences
import TratadoAnalisis.Cauchy.BisectionWidths

namespace TratadoAnalisis.Cauchy.Chapter09Tails

universe u

open Naturals.Foundational Integers.Order
open Rationals.Additive Rationals.TotalOrder Rationals.AbsoluteValue
open RationalSequences SequenceOperations RationalConvergence CauchySequences
open Bisection BisectionWidths Chapter09NullSequences

theorem ofSequence_eq_of_same_tail (original : RationalCauchySequence.{u})
    {changed start : ZFSet.{u}} (hrat : changed ∈ rationalSequences) (hstart : start ∈ omegaTA)
    (hsame : ∀ idx ∈ omegaTA, NatLETA start idx → ∀ lhs rhs,
      SequenceValue changed idx lhs → SequenceValue original.val idx rhs → lhs = rhs) :
    ∃ hchanged : changed ∈ cauchySequences,
      CauchyQuotient.ofSequence ⟨changed, hchanged⟩ = CauchyQuotient.ofSequence original := by
  have hcauchy := TA_DEF_00111_mem_cauchySequences_iff.mp original.property
  have htransfer : ∀ idx ∈ omegaTA, NatLETA start idx → ∀ term,
      SequenceValue changed idx term → SequenceValue original.val idx term := by
    intro idx hidx hlate term hterm
    obtain ⟨value, ⟨_, hvalue⟩, _⟩ := sequenceValue_exists_unique hcauchy.1 hidx
    rw [hsame idx hidx hlate term value hterm hvalue]
    exact hvalue
  have hchanged : changed ∈ cauchySequences := by
    refine TA_DEF_00111_mem_cauchySequences_iff.mpr ⟨hrat, ?_⟩
    intro eps heps hpos
    obtain ⟨cutoff, hcutoff, htail⟩ := hcauchy.2 eps heps hpos
    obtain ⟨bound, hbound, hs, hc⟩ := common_upper_index hstart hcutoff
    refine ⟨bound, hbound, ?_⟩
    intro first second hfirst hsecond hf hsnd lhs rhs hlhs hrhs
    exact htail first second hfirst hsecond (tail_index_trans hc hf) (tail_index_trans hc hsnd)
      lhs rhs (htransfer first hfirst (tail_index_trans hs hf) lhs hlhs)
      (htransfer second hsecond (tail_index_trans hs hsnd) rhs hrhs)
  refine ⟨hchanged, CauchyQuotient.ofSequence_eq_iff.mpr
    ((cauchyEquivalent_iff_close _ _).mpr ?_)⟩
  intro eps _ hpos
  refine ⟨start, hstart, ?_⟩
  intro idx hidx hlate lhs rhs hlhs hrhs
  rw [hsame idx hidx hlate lhs rhs hlhs hrhs]
  exact withinDistance_self (sequenceValue_mem hcauchy.1 hrhs) hpos

theorem bisectWidths_positive_null :
    seqSub (upperBisection : ZFSet.{u}) lowerBisection ∈ nullSequences ∧
      ∀ idx ∈ (omegaTA : ZFSet.{u}), ∀ width,
        SequenceValue (seqSub upperBisection lowerBisection) idx width → RatLT ratZero width := by
  have hrat := seqSub_mem (upperBisection_mem : (upperBisection : ZFSet.{u}) ∈ rationalSequences)
    lowerBisection_mem
  have hwidth : ∀ idx ∈ (omegaTA : ZFSet.{u}), ∀ width,
      SequenceValue (seqSub upperBisection lowerBisection) idx width → BisectWidth idx width := by
    intro idx hidx width hvalue
    obtain ⟨lower, upper, hstate⟩ := bisectAt_exists hidx
    obtain ⟨hlower, hupper⟩ := bisectAt_values hidx hstate
    exact ⟨lower, upper, hstate, (seqSub_value_iff upperBisection_mem lowerBisection_mem
      hidx hupper hlower (sequenceValue_mem hrat hvalue)).mp hvalue⟩
  refine ⟨mem_nullSequences_iff_abs.mpr ⟨hrat, ?_⟩,
    fun idx hidx width hvalue => bisectWidth_positive hidx (hwidth idx hidx width hvalue)⟩
  intro eps heps hpos
  obtain ⟨start, hstart, hsmall⟩ := TA_LEM_00031_widths_small heps hpos
  refine ⟨start, hstart, ?_⟩
  intro idx hidx hlate width hvalue
  obtain ⟨hpositive, hlt⟩ := hsmall idx hidx hlate width (hwidth idx hidx width hvalue)
  obtain ⟨norm, habs, _⟩ := ratAbs_exists_unique (sequenceValue_mem hrat hvalue)
  exact ⟨norm, habs, (ratAbs_of_nonnegative habs hpositive.1).symm ▸ hlt⟩

theorem exists_pointwise_lt_same_class :
    ∃ left right : RationalCauchySequence.{u},
      CauchyQuotient.ofSequence left = CauchyQuotient.ofSequence right ∧
      ∀ idx ∈ omegaTA, ∀ lhs rhs,
        SequenceValue left.val idx lhs → SequenceValue right.val idx rhs → RatLT lhs rhs := by
  obtain ⟨hnull, hpositive⟩ := bisectWidths_positive_null.{u}
  let widths : RationalCauchySequence.{u} :=
    ⟨seqSub upperBisection lowerBisection, nullSequences_subset hnull⟩
  refine ⟨RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA, widths,
    ((ofSequence_eq_zero_iff_mem_nullSequences widths).mpr hnull).symm, ?_⟩
  intro idx hidx lhs rhs hlhs hrhs
  rw [(constantSequence_value_iff ratZero_mem_rationalsTA hidx).mp hlhs]
  exact hpositive idx hidx rhs hrhs

end TratadoAnalisis.Cauchy.Chapter09Tails
