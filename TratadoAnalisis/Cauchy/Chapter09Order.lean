import TratadoAnalisis.Cauchy.Chapter09NullSequences
import TratadoAnalisis.Cauchy.Order

namespace TratadoAnalisis.Cauchy.Chapter09Order

universe u

open Naturals.Foundational Naturals.Recursion
open Foundations.SetRelations
open RationalSequences SequenceOperations CauchySequences RationalConvergence
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.Signs
open Rationals.TotalOrder Rationals.NoSupremumSqrtTwo Rationals.DifferenceOrder
open Chapter09NullSequences

def asymptoticComparison : ZFSet.{u} :=
  ZFSet.sep (fun entry => ∃ left right : RationalCauchySequence.{u},
      entry = ZFSet.pair left.val right.val ∧ AsymptoticLE left right)
    (cartesianProductFoundational cauchySequences cauchySequences)

theorem asymptoticComparison_isRelation :
    IsRelation cauchySequences cauchySequences (asymptoticComparison : ZFSet.{u}) :=
  fun _ hentry => (ZFSet.mem_sep.mp hentry).1

theorem asymptoticComparison_iff (left right : RationalCauchySequence.{u}) :
    ZFSet.pair left.val right.val ∈ asymptoticComparison ↔ AsymptoticLE left right := by
  constructor
  · intro hentry
    obtain ⟨_, first, second, heq, hle⟩ := ZFSet.mem_sep.mp hentry
    obtain ⟨hfirst, hsecond⟩ := ZFSet.pair_injective heq
    exact (Subtype.ext hfirst : left = first).symm ▸
      (Subtype.ext hsecond : right = second).symm ▸ hle
  · intro hle
    exact ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr
      ⟨left.property, right.property⟩, left, right, rfl, hle⟩

theorem eventualNegativeMargin_iff {seq : ZFSet.{u}} (hseq : seq ∈ rationalSequences) :
    EventualNegativeMargin seq ↔
      ∃ delta ∈ rationalsTA, RatLT ratZero delta ∧ ∃ opposite, RatNeg delta opposite ∧
        ∃ start ∈ omegaTA, TailProperty seq start (fun term => RatLT term opposite) := by
  constructor
  · rintro ⟨delta, hdelta, hpos, start, hstart, htail⟩
    obtain ⟨opposite, hopposite, hneg⟩ := ratNeg_exists hdelta
    refine ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, ?_⟩
    intro idx hidx hlate term hterm
    have hrat := sequenceValue_mem hseq hterm
    obtain ⟨negTerm, _, hnegTerm⟩ := ratNeg_exists hrat
    exact (TA_LEM_00020_clause2_neg_lt_iff hrat hopposite hnegTerm
      (ratNeg_symm_rel hdelta hneg)).mpr (htail idx hidx hlate term negTerm hterm hnegTerm)
  · rintro ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, htail⟩
    refine ⟨delta, hdelta, hpos, start, hstart, ?_⟩
    intro idx hidx hlate term negTerm hterm hnegTerm
    exact (TA_LEM_00020_clause2_neg_lt_iff (sequenceValue_mem hseq hterm)
      (funcFoundational_value_mem ratNegGraph_isFunc hneg) hnegTerm
      (ratNeg_symm_rel hdelta hneg)).mp (htail idx hidx hlate term hterm)

theorem eventual_sign_of_not_null (em : ∀ prop : Prop, prop ∨ ¬prop)
    (seq : RationalCauchySequence.{u}) (hnot : seq.val ∉ nullSequences) :
    ∃ delta ∈ rationalsTA, RatLT ratZero delta ∧ ∃ opposite, RatNeg delta opposite ∧
      ∃ start ∈ omegaTA,
        (TailProperty seq.val start (RatLT delta) ∨
          TailProperty seq.val start (fun term => RatLT term opposite)) ∧
        ¬ (TailProperty seq.val start (RatLT delta) ∧
          TailProperty seq.val start (fun term => RatLT term opposite)) := by
  have hc := TA_DEF_00111_mem_cauchySequences_iff.mp seq.property
  have hsep := eventuallySeparatedFromZero_of_not_converges em hc
    (fun hlim => hnot (mem_nullSequences_iff.mpr hlim))
  have hdisjoint {delta opposite start : ZFSet.{u}} (hdelta : delta ∈ rationalsTA)
      (hpos : RatLT ratZero delta) (hneg : RatNeg delta opposite) (hstart : start ∈ omegaTA) :
      ¬ (TailProperty seq.val start (RatLT delta) ∧
        TailProperty seq.val start (fun term => RatLT term opposite)) :=
    fun hboth => eventual_sign_margins_disjoint hc.1
      ⟨delta, hdelta, hpos, start, hstart, hboth.1⟩
      ((eventualNegativeMargin_iff hc.1).mpr
        ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, hboth.2⟩)
  rcases eventual_sign_dichotomy hc hsep with hpositive | hnegative
  · obtain ⟨delta, hdelta, hpos, start, hstart, htail⟩ := hpositive
    obtain ⟨opposite, _, hneg⟩ := ratNeg_exists hdelta
    exact ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, Or.inl htail,
      hdisjoint hdelta hpos hneg hstart⟩
  · obtain ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, htail⟩ :=
      (eventualNegativeMargin_iff hc.1).mp hnegative
    exact ⟨delta, hdelta, hpos, opposite, hneg, start, hstart, Or.inr htail,
      hdisjoint hdelta hpos hneg hstart⟩

def cauchyOrder : ZFSet.{u} :=
  ZFSet.sep (fun entry => ∃ left right : RationalCauchySequence.{u},
      entry = ZFSet.pair (cauchyClass left) (cauchyClass right) ∧
        ZFSet.pair left.val right.val ∈ asymptoticComparison)
    (cartesianProductFoundational cauchyQuotientTA cauchyQuotientTA)

theorem cauchyOrder_isRelation :
    IsRelation cauchyQuotientTA cauchyQuotientTA (cauchyOrder : ZFSet.{u}) :=
  fun _ hentry => (ZFSet.mem_sep.mp hentry).1

theorem cauchyOrder_iff (left right : CauchyQuotient.{u}) :
    ZFSet.pair left.val right.val ∈ cauchyOrder ↔ left.le right := by
  constructor
  · intro hentry
    obtain ⟨_, first, second, heq, hrel⟩ := ZFSet.mem_sep.mp hentry
    obtain ⟨hfirst, hsecond⟩ := ZFSet.pair_injective heq
    exact ⟨first, second, Subtype.ext hfirst.symm, Subtype.ext hsecond.symm,
      (asymptoticComparison_iff first second).mp hrel⟩
  · rintro ⟨first, second, rfl, rfl, hle⟩
    exact ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr
      ⟨(CauchyQuotient.ofSequence first).property, (CauchyQuotient.ofSequence second).property⟩,
      first, second, rfl, (asymptoticComparison_iff first second).mpr hle⟩

theorem eventualStrictMargin_iff_positive_difference (left right : RationalCauchySequence.{u}) :
    EventualStrictMargin left right ↔ EventualPositiveMargin (seqSub right.val left.val) := by
  refine ⟨?_, margin_of_positive_difference left right⟩
  rintro ⟨delta, hdelta, hpos, start, hstart, htail⟩
  refine ⟨delta, hdelta, hpos, start, hstart, ?_⟩
  intro idx hidx hlate diff hdiff
  have hleft := cauchySequences_subset left.property
  have hright := cauchySequences_subset right.property
  obtain ⟨first, ⟨hfirst, hvalFirst⟩, _⟩ := sequenceValue_exists_unique hleft hidx
  obtain ⟨second, ⟨hsecond, hvalSecond⟩, _⟩ := sequenceValue_exists_unique hright hidx
  have hrat := sequenceValue_mem (seqSub_mem hright hleft) hdiff
  have hsub := (seqSub_value_iff hright hleft hidx hvalSecond hvalFirst hrat).mp hdiff
  obtain ⟨sum, _, hsum⟩ := ratAdd_exists hfirst hdelta
  exact ratLT_add_cancel_right_local hdelta hrat hfirst
    (ratAdd_comm_rel hfirst hdelta hsum) (ratSub_add_cancel hsecond hfirst hsub)
    (htail idx hidx hlate first second sum hvalFirst hvalSecond hsum)

theorem ofSequence_lt_of_positive_difference {left right : RationalCauchySequence.{u}}
    (hmargin : EventualPositiveMargin (seqSub right.val left.val)) :
    (CauchyQuotient.ofSequence left).lt (CauchyQuotient.ofSequence right) :=
  CauchyQuotient.ofSequence_lt_of_eventualStrictMargin
    (margin_of_positive_difference left right hmargin)

theorem ofSequence_lt_iff_positive_difference (em : ∀ prop : Prop, prop ∨ ¬prop)
    (left right : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence left).lt (CauchyQuotient.ofSequence right) ↔
      EventualPositiveMargin (seqSub right.val left.val) :=
  (CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin em).trans
    (eventualStrictMargin_iff_positive_difference left right)

end TratadoAnalisis.Cauchy.Chapter09Order
