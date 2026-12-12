import TratadoAnalisis.Cauchy.ConvergentIsCauchy
import TratadoAnalisis.Cauchy.Inverse
import TratadoAnalisis.Foundations.SetRelations

namespace TratadoAnalisis.Cauchy.Chapter09NullSequences

universe u

open Naturals.Foundational Naturals.Recursion
open Foundations.BinaryQuotient Foundations.SetRelations
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.Field Rationals.OrderDefinition Rationals.TotalOrder Rationals.StrictOrder
open Rationals.Signs Rationals.AbsoluteValue Rationals.Division Rationals.PositiveProducts
open Rationals.NoSupremumSqrtTwo
open RationalSequences SequenceOperations RationalConvergence CauchySequences
open ConvergentIsCauchy BoundedSequences

def nullSequences : ZFSet.{u} :=
  ZFSet.sep (fun seq => RationalConverges seq ratZero) rationalSequences

theorem mem_nullSequences_iff {seq : ZFSet.{u}} :
    seq ∈ nullSequences ↔ RationalConverges seq ratZero :=
  ⟨fun hseq => (ZFSet.mem_sep.mp hseq).2, fun hseq => ZFSet.mem_sep.mpr ⟨hseq.1, hseq⟩⟩

theorem mem_nullSequences_iff_abs {seq : ZFSet.{u}} :
    seq ∈ nullSequences ↔ seq ∈ rationalSequences ∧
      ∀ eps ∈ rationalsTA, RatLT ratZero eps →
        ∃ start ∈ omegaTA, TailProperty seq start
          (fun term => ∃ norm, RatAbs term norm ∧ RatLT norm eps) := by
  rw [mem_nullSequences_iff]
  have htail (hseq : seq ∈ rationalSequences) (eps start : ZFSet.{u}) :
      TailProperty seq start (fun term => WithinDistance term ratZero eps) ↔
      TailProperty seq start (fun term => ∃ norm, RatAbs term norm ∧ RatLT norm eps) := by
    apply tailProperty_iff hseq
    intro term hterm
    exact exists_congr fun _ => and_congr_left fun _ => distance_zero_right_iff_abs hterm
  constructor
  · rintro ⟨hseq, _, hlim⟩
    refine ⟨hseq, ?_⟩
    intro eps heps hpos
    obtain ⟨start, hstart, hsmall⟩ := hlim eps heps hpos
    exact ⟨start, hstart, (htail hseq eps start).mp hsmall⟩
  · rintro ⟨hseq, hlim⟩
    refine ⟨hseq, ratZero_mem_rationalsTA, ?_⟩
    intro eps heps hpos
    obtain ⟨start, hstart, hsmall⟩ := hlim eps heps hpos
    exact ⟨start, hstart, (htail hseq eps start).mpr hsmall⟩

theorem nullSequences_subset : (nullSequences : ZFSet.{u}) ⊆ cauchySequences :=
  fun _ hseq => TA_THM_00059_convergent_mem_cauchySequences (mem_nullSequences_iff.mp hseq)

theorem constant_zero_mem_nullSequences :
    constantSequence (ratZero : ZFSet.{u}) ∈ nullSequences :=
  mem_nullSequences_iff.mpr (TA_PRO_00112_constant_converges ratZero_mem_rationalsTA)

theorem seqAdd_mem_nullSequences {left right : ZFSet.{u}}
    (hleft : left ∈ nullSequences) (hright : right ∈ nullSequences) :
    seqAdd left right ∈ nullSequences := by
  obtain ⟨hl, hlimLeft⟩ := mem_nullSequences_iff_abs.mp hleft
  obtain ⟨hr, hlimRight⟩ := mem_nullSequences_iff_abs.mp hright
  refine mem_nullSequences_iff_abs.mpr ⟨seqAdd_mem hl hr, ?_⟩
  intro eps heps hpos
  obtain ⟨half, hhalf, hpositive, hdouble⟩ := positive_half heps hpos
  obtain ⟨first, hfirst, hsmallLeft⟩ := hlimLeft half hhalf hpositive
  obtain ⟨second, hsecond, hsmallRight⟩ := hlimRight half hhalf hpositive
  obtain ⟨start, hstart, hfst, hsnd⟩ := common_upper_index hfirst hsecond
  refine ⟨start, hstart, ?_⟩
  intro idx hidx hlate sum hsum
  obtain ⟨lhs, ⟨_, hlhs⟩, _⟩ := sequenceValue_exists_unique hl hidx
  obtain ⟨rhs, ⟨_, hrhs⟩, _⟩ := sequenceValue_exists_unique hr hidx
  have hsumQ := sequenceValue_mem (seqAdd_mem hl hr) hsum
  have hadd := (seqAdd_value_iff hl hr hidx hlhs hrhs hsumQ).mp hsum
  obtain ⟨_, habsL, hltL⟩ := hsmallLeft idx hidx (tail_index_trans hfst hlate) lhs hlhs
  obtain ⟨_, habsR, hltR⟩ := hsmallRight idx hidx (tail_index_trans hsnd hlate) rhs hrhs
  have hnormL := (ratAbs_mem habsL).2
  have hnormR := (ratAbs_mem habsR).2
  obtain ⟨_, hbound, hnormSum⟩ := ratAdd_exists hnormL hnormR
  obtain ⟨norm, habs, _⟩ := ratAbs_exists_unique hsumQ
  exact ⟨norm, habs, ratLE_lt_trans (ratAbs_mem habs).2 hbound heps
    (ratAbs_triangle habsL habsR habs hadd hnormSum)
    (ratAdd_pair_lt hnormL hnormR hhalf hhalf hltL hltR hnormSum hdouble)⟩

theorem seqNeg_mem_nullSequences {seq : ZFSet.{u}} (hseq : seq ∈ nullSequences) :
    seqNeg seq ∈ nullSequences := by
  obtain ⟨hrat, hlim⟩ := mem_nullSequences_iff_abs.mp hseq
  refine mem_nullSequences_iff_abs.mpr ⟨seqNeg_mem hrat, ?_⟩
  intro eps heps hpos
  obtain ⟨start, hstart, hsmall⟩ := hlim eps heps hpos
  refine ⟨start, hstart, ?_⟩
  intro idx hidx hlate neg hneg
  obtain ⟨term, ⟨_, hterm⟩, _⟩ := sequenceValue_exists_unique hrat hidx
  have hnegQ := sequenceValue_mem (seqNeg_mem hrat) hneg
  have hop := (seqNeg_value_iff hrat hidx hterm hnegQ).mp hneg
  obtain ⟨_, habs, hlt⟩ := hsmall idx hidx hlate term hterm
  obtain ⟨norm, habsNeg, _⟩ := ratAbs_exists_unique hnegQ
  exact ⟨norm, habsNeg, (ratAbs_neg hop habs habsNeg).symm ▸ hlt⟩

theorem seqSub_mem_nullSequences {left right : ZFSet.{u}}
    (hleft : left ∈ nullSequences) (hright : right ∈ nullSequences) :
    seqSub left right ∈ nullSequences :=
  seqAdd_mem_nullSequences hleft (seqNeg_mem_nullSequences hright)

theorem seqMul_mem_nullSequences_of_bounded {left right : ZFSet.{u}}
    (hleft : RationalBounded left) (hright : right ∈ nullSequences) :
    seqMul left right ∈ nullSequences := by
  obtain ⟨hl, bound, hbound, hnonneg, hbounded⟩ := hleft
  obtain ⟨hr, hlim⟩ := mem_nullSequences_iff_abs.mp hright
  refine mem_nullSequences_iff_abs.mpr ⟨seqMul_mem hl hr, ?_⟩
  intro eps heps hpos
  obtain ⟨scale, hscale, hsum⟩ := ratAdd_exists hbound ratOne_mem_rationalsTA
  have hbounds := ratAdd_nonnegative_bounds hbound ratOne_mem_rationalsTA
    hnonneg ratZero_lt_one.1 hsum
  have hscalePos := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA ratOne_mem_rationalsTA
    hscale ratZero_lt_one hbounds.2.2
  obtain ⟨delta, hdelta, hdiv⟩ := ratDiv_exists heps
    (mem_ratNonzeroTA_iff.mpr ⟨hscale, Ne.symm hscalePos.2⟩)
  have hdeltaPos := ratDiv_positive heps hscale hpos hscalePos hdiv
  obtain ⟨start, hstart, hsmall⟩ := hlim delta hdelta hdeltaPos
  refine ⟨start, hstart, ?_⟩
  intro idx hidx hlate prod hprod
  obtain ⟨lhs, ⟨hlQ, hlhs⟩, _⟩ := sequenceValue_exists_unique hl hidx
  obtain ⟨rhs, ⟨hrQ, hrhs⟩, _⟩ := sequenceValue_exists_unique hr hidx
  have hprodQ := sequenceValue_mem (seqMul_mem hl hr) hprod
  have hmul := (seqMul_value_iff hl hr hidx hlhs hrhs hprodQ).mp hprod
  obtain ⟨_, habs, hlt⟩ := hsmall idx hidx hlate rhs hrhs
  exact ratAbs_mul_small hlQ hscale hscalePos hdelta
    (ratDiv_mul_denominator heps hscale hscalePos hdiv)
    (fun norm hnorm => ratLE_trans (ratAbs_mem hnorm).2 hbound hscale
      (hbounded idx hidx lhs norm hlhs hnorm) hbounds.2.1)
    (ratMul_comm_rel hlQ hrQ hmul) habs hlt

theorem seqMul_mem_nullSequences_of_cauchy {left right : ZFSet.{u}}
    (hleft : left ∈ cauchySequences) (hright : right ∈ nullSequences) :
    seqMul left right ∈ nullSequences :=
  seqMul_mem_nullSequences_of_bounded
    (TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp hleft)) hright

theorem cauchyEquivalent_iff_sub_mem_nullSequences (left right : RationalCauchySequence.{u}) :
    CauchyEquivalent left right ↔ seqSub left.val right.val ∈ nullSequences :=
  mem_nullSequences_iff.symm

def cauchyEquivalenceRelation : ZFSet.{u} :=
  ZFSet.sep (fun entry => ∃ left right, entry = ZFSet.pair left right ∧
    seqSub left right ∈ nullSequences) (cartesianProductFoundational cauchySequences cauchySequences)

theorem relates_cauchyEquivalenceRelation_iff (left right : RationalCauchySequence.{u}) :
    Relates cauchyEquivalenceRelation left.val right.val ↔ CauchyEquivalent left right := by
  rw [cauchyEquivalent_iff_sub_mem_nullSequences]
  constructor
  · intro hrel
    obtain ⟨_, _, _, heq, hnull⟩ := ZFSet.mem_sep.mp hrel
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
    exact hnull
  · intro hnull
    exact ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr ⟨left.property, right.property⟩,
      left.val, right.val, rfl, hnull⟩

theorem cauchyEquivalenceRelation_isEquivalenceRelation :
    IsEquivalenceRelation cauchySequences (cauchyEquivalenceRelation : ZFSet.{u}) := by
  refine ⟨fun _ hentry => (ZFSet.mem_sep.mp hentry).1, ?_, ?_, ?_⟩
  · intro seq hseq
    exact (relates_cauchyEquivalenceRelation_iff ⟨seq, hseq⟩ ⟨seq, hseq⟩).mpr
      (cauchyEquivalent_refl _)
  · intro left hl right hr hrel
    exact (relates_cauchyEquivalenceRelation_iff ⟨right, hr⟩ ⟨left, hl⟩).mpr
      (cauchyEquivalent_symm ((relates_cauchyEquivalenceRelation_iff _ _).mp hrel))
  · intro left hl mid hm right hr hfirst hsecond
    exact (relates_cauchyEquivalenceRelation_iff ⟨left, hl⟩ ⟨right, hr⟩).mpr
      (cauchyEquivalent_trans (b := ⟨mid, hm⟩)
        ((relates_cauchyEquivalenceRelation_iff _ _).mp hfirst)
        ((relates_cauchyEquivalenceRelation_iff _ _).mp hsecond))

theorem cauchyClass_eq_classOf (seq : RationalCauchySequence.{u}) :
    cauchyClass seq = classOf cauchySequences (Relates cauchyEquivalenceRelation) seq.val := by
  apply ZFSet.ext
  intro other
  constructor
  · intro hmem
    have hother := (ZFSet.mem_sep.mp hmem).1
    exact ZFSet.mem_sep.mpr ⟨hother, (relates_cauchyEquivalenceRelation_iff seq
      ⟨other, hother⟩).mpr (cauchyEquivalent_symm (mem_cauchyClass_iff.mp hmem))⟩
  · intro hmem
    obtain ⟨hother, hrel⟩ := ZFSet.mem_sep.mp hmem
    exact (mem_cauchyClass_iff (b := ⟨other, hother⟩)).mpr
      (cauchyEquivalent_symm ((relates_cauchyEquivalenceRelation_iff seq ⟨other, hother⟩).mp hrel))

theorem cauchyQuotientTA_eq_quotientSet :
    (cauchyQuotientTA : ZFSet.{u}) =
      quotientSet cauchySequences (Relates cauchyEquivalenceRelation) := by
  apply ZFSet.ext
  intro cls
  rw [mem_cauchyQuotientTA_iff, mem_quotientSet_iff]
  constructor
  · rintro ⟨seq, rfl⟩
    exact ⟨seq.val, seq.property, cauchyClass_eq_classOf seq⟩
  · rintro ⟨seq, hseq, rfl⟩
    exact ⟨⟨seq, hseq⟩, (cauchyClass_eq_classOf ⟨seq, hseq⟩).symm⟩

theorem ofSequence_eq_iff_sub_mem_nullSequences (left right : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence left = CauchyQuotient.ofSequence right ↔
      seqSub left.val right.val ∈ nullSequences :=
  CauchyQuotient.ofSequence_eq_iff.trans (cauchyEquivalent_iff_sub_mem_nullSequences left right)

theorem ofSequence_eq_zero_iff_mem_nullSequences (seq : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence seq = CauchyQuotient.zero ↔ seq.val ∈ nullSequences :=
  (CauchyQuotient.ofSequence_eq_zero_iff seq).trans mem_nullSequences_iff.symm

theorem ofSequence_ne_zero_iff_not_mem_nullSequences (seq : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence seq ≠ CauchyQuotient.zero ↔ seq.val ∉ nullSequences :=
  not_congr (ofSequence_eq_zero_iff_mem_nullSequences seq)

end TratadoAnalisis.Cauchy.Chapter09NullSequences
