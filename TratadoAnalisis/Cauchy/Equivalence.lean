import TratadoAnalisis.Cauchy.CauchySequences

/-! Equivalencia de sucesiones racionales de Cauchy por diferencia de límite cero. -/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.ArithmeticBridge
open Integers.Order
open Rationals.Construction Rationals.Additive Rationals.Algebra
open Rationals.TotalOrder Rationals.Signs Rationals.AbsoluteValue
open RationalSequences SequenceOperations RationalDistance RationalConvergence CauchySequences

/-- Elementos del conjunto conjuntista de sucesiones racionales de Cauchy. -/
abbrev RationalCauchySequence := {q : ZFSet.{u} // q ∈ cauchySequences}

/-- La diferencia puntual converge al cero racional del tratado. -/
def CauchyEquivalent (a b : RationalCauchySequence.{u}) : Prop :=
  RationalConverges (seqSub a.val b.val) ratZero

private theorem withinDistance_sub_zero_iff {x y t e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (ht : RatSub x y t) :
    WithinDistance t ratZero e ↔ WithinDistance x y e := by
  have htQ := ratSub_value_mem ht
  have hzero : RatSub t ratZero t :=
    (ratSub_iff_add htQ ratZero_mem_rationalsTA htQ).mpr (ratAdd_zero_right_rel htQ)
  constructor
  · rintro ⟨r, ⟨s, hs, habs⟩, hre⟩
    have eq := RatSub_unique htQ ratZero_mem_rationalsTA hs hzero
    subst s
    exact ⟨r, ⟨t, ht, habs⟩, hre⟩
  · rintro ⟨r, ⟨s, hs, habs⟩, hre⟩
    have eq := RatSub_unique hx hy hs ht
    subst s
    exact ⟨r, ⟨t, hzero, habs⟩, hre⟩

/-- Los valores de las dos sucesiones se acercan en un mismo índice. -/
private def CloseAtSameIndex (a b : ZFSet.{u}) : Prop :=
  ∀ e : ZFSet.{u}, e ∈ rationalsTA → RatLT ratZero e →
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
      ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
        ∀ x y : ZFSet.{u}, SequenceValue a n x → SequenceValue b n y → WithinDistance x y e

private theorem cauchyEquivalent_iff_close (a b : RationalCauchySequence.{u}) :
    CauchyEquivalent a b ↔ CloseAtSameIndex a.val b.val := by
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have hsub := seqSub_mem ha hb
  constructor
  · intro h e he hepos
    obtain ⟨N, hN, htail⟩ := h.2.2 e he hepos
    refine ⟨N, hN, ?_⟩
    intro n hn hNn x y hx hy
    have hxQ := sequenceValue_mem ha hx
    have hyQ := sequenceValue_mem hb hy
    obtain ⟨t, htQ, ht⟩ := ratSub_exists hxQ hyQ
    have hv := (seqSub_value_iff ha hb hn hx hy htQ).mpr ht
    exact (withinDistance_sub_zero_iff hxQ hyQ ht).mp (htail n hn hNn t hv)
  · intro h
    refine ⟨hsub, ratZero_mem_rationalsTA, ?_⟩
    intro e he hepos
    obtain ⟨N, hN, htail⟩ := h e he hepos
    refine ⟨N, hN, ?_⟩
    intro n hn hNn t hv
    obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
    obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
    have ht := (seqSub_value_iff ha hb hn hx hy (sequenceValue_mem hsub hv)).mp hv
    exact (withinDistance_sub_zero_iff hxQ hyQ ht).mpr (htail n hn hNn x y hx hy)

theorem cauchyEquivalent_refl (a : RationalCauchySequence.{u}) : CauchyEquivalent a a := by
  apply (cauchyEquivalent_iff_close a a).mpr
  intro e _ hepos
  refine ⟨∅, omegaTA_isInductive.1, ?_⟩
  intro n hn _ x y hx hy
  have ha := cauchySequences_subset a.property
  have eq := sequenceValue_unique ha hn hx hy
  subst y
  exact withinDistance_self (sequenceValue_mem ha hx) hepos

theorem cauchyEquivalent_symm {a b : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) : CauchyEquivalent b a := by
  apply (cauchyEquivalent_iff_close b a).mpr
  intro e he hepos
  obtain ⟨N, hN, htail⟩ := (cauchyEquivalent_iff_close a b).mp hab e he hepos
  refine ⟨N, hN, ?_⟩
  intro n hn hNn y x hy hx
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hyQ := sequenceValue_mem (cauchySequences_subset b.property) hy
  exact withinDistance_symm hxQ hyQ (htail n hn hNn x y hx hy)

private theorem tail_index_trans {a b c : ZFSet.{u}}
    (hab : NatLETA a b) (hbc : NatLETA b c) : NatLETA a c := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hbc.2.1
  exact (NatLETA_natEncode_iff A C).mpr
    (Nat.le_trans ((NatLETA_natEncode_iff A B).mp hab) ((NatLETA_natEncode_iff B C).mp hbc))

theorem cauchyEquivalent_trans {a b c : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) (hbc : CauchyEquivalent b c) : CauchyEquivalent a c := by
  apply (cauchyEquivalent_iff_close a c).mpr
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨N, hN, habTail⟩ := (cauchyEquivalent_iff_close a b).mp hab d hd hdpos
  obtain ⟨M, hM, hbcTail⟩ := (cauchyEquivalent_iff_close b c).mp hbc d hd hdpos
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  refine ⟨K, hK, ?_⟩
  intro n hn hKn x z hx hz
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ :=
    sequenceValue_exists_unique (cauchySequences_subset b.property) hn
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hzQ := sequenceValue_mem (cauchySequences_subset c.property) hz
  -- La triangular aplica la identidad (x - y) + (y - z) = x - z.
  exact withinDistance_triangle hxQ hyQ hzQ hd hdouble
    (habTail n hn (tail_index_trans hNK hKn) x y hx hy)
    (hbcTail n hn (tail_index_trans hMK hKn) y z hy hz)

theorem cauchyEquivalent_equivalence : Equivalence CauchyEquivalent.{u} where
  refl := cauchyEquivalent_refl
  symm := cauchyEquivalent_symm
  trans := cauchyEquivalent_trans

/-! ## Suma puntual y compatibilidad con la equivalencia -/

open Naturals.Recursion

private theorem withinDistance_translate_rel {x y z xz yz e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (hz : z ∈ rationalsTA)
    (hxz : RatAdd x z xz) (hyz : RatAdd y z yz)
    (h : WithinDistance x y e) : WithinDistance xz yz e := by
  obtain ⟨r, hr, hre⟩ := h
  obtain ⟨s, hs, _⟩ := distance_exists_unique
    (funcFoundational_value_mem ratAddGraph_isFunc hxz)
    (funcFoundational_value_mem ratAddGraph_isFunc hyz)
  have eq := distance_translate hx hy hz hxz hyz hr hs
  exact ⟨s, hs, eq.symm ▸ hre⟩

private theorem withinDistance_add_pair {x y x' y' s t d e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hx' : x' ∈ rationalsTA) (hy' : y' ∈ rationalsTA)
    (hs : RatAdd x y s) (ht : RatAdd x' y' t)
    (hd : d ∈ rationalsTA) (hdouble : RatAdd d d e)
    (hxx' : WithinDistance x x' d) (hyy' : WithinDistance y y' d) :
    WithinDistance s t e := by
  obtain ⟨m, hm, hmid⟩ := ratAdd_exists hx' hy
  have hsm := withinDistance_translate_rel hx hx' hy hs hmid hxx'
  have hmt := withinDistance_translate_rel hy hy' hx'
    (ratAdd_comm_rel hx' hy hmid) (ratAdd_comm_rel hx' hy' ht) hyy'
  exact withinDistance_triangle
    (funcFoundational_value_mem ratAddGraph_isFunc hs) hm
    (funcFoundational_value_mem ratAddGraph_isFunc ht) hd hdouble hsm hmt

private theorem seqAdd_value_parts {a b n s : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hn : n ∈ omegaTA)
    (hs : SequenceValue (seqAdd a b) n s) :
    ∃ x y : ZFSet.{u}, (x ∈ rationalsTA ∧ SequenceValue a n x) ∧
      (y ∈ rationalsTA ∧ SequenceValue b n y) ∧ RatAdd x y s := by
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  have hsQ := sequenceValue_mem (seqAdd_mem ha hb) hs
  exact ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, (seqAdd_value_iff ha hb hn hx hy hsQ).mp hs⟩

/-- La suma puntual de dos sucesiones racionales de Cauchy es de Cauchy. -/
theorem seqAdd_mem_cauchySequences {a b : ZFSet.{u}}
    (ha : a ∈ cauchySequences) (hb : b ∈ cauchySequences) :
    seqAdd a b ∈ cauchySequences := by
  have hca := TA_DEF_00111_mem_cauchySequences_iff.mp ha
  have hcb := TA_DEF_00111_mem_cauchySequences_iff.mp hb
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨seqAdd_mem hca.1 hcb.1, ?_⟩
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨M, hM, haTail⟩ := hca.2 d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := hcb.2 d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro m n hm hn hKm hKn s t hs ht
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hsumS⟩ := seqAdd_value_parts hca.1 hcb.1 hm hs
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hsumT⟩ := seqAdd_value_parts hca.1 hcb.1 hn ht
  have hxx' := haTail m n hm hn
    (tail_index_trans hMK hKm) (tail_index_trans hMK hKn) x x' hx hx'
  have hyy' := hbTail m n hm hn
    (tail_index_trans hNK hKm) (tail_index_trans hNK hKn) y y' hy hy'
  exact withinDistance_add_pair hxQ hyQ hx'Q hy'Q hsumS hsumT hd hdouble hxx' hyy'

/-- Suma puntual en el subtipo de sucesiones de Cauchy. -/
def RationalCauchySequence.add (a b : RationalCauchySequence.{u}) :
    RationalCauchySequence.{u} :=
  ⟨seqAdd a.val b.val, seqAdd_mem_cauchySequences a.property b.property⟩

/-- La suma puntual respeta la equivalencia simultáneamente en ambos sumandos. -/
theorem cauchyEquivalent_add_congr {a a' b b' : RationalCauchySequence.{u}}
    (haa' : CauchyEquivalent a a') (hbb' : CauchyEquivalent b b') :
    CauchyEquivalent (a.add b) (a'.add b') := by
  apply (cauchyEquivalent_iff_close (a.add b) (a'.add b')).mpr
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have ha' := cauchySequences_subset a'.property
  have hb' := cauchySequences_subset b'.property
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨M, hM, haTail⟩ := (cauchyEquivalent_iff_close a a').mp haa' d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := (cauchyEquivalent_iff_close b b').mp hbb' d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro n hn hKn s t hs ht
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hsumS⟩ := seqAdd_value_parts ha hb hn hs
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hsumT⟩ := seqAdd_value_parts ha' hb' hn ht
  exact withinDistance_add_pair hxQ hyQ hx'Q hy'Q hsumS hsumT hd hdouble
    (haTail n hn (tail_index_trans hMK hKn) x x' hx hx')
    (hbTail n hn (tail_index_trans hNK hKn) y y' hy hy')

end TratadoAnalisis.Cauchy
