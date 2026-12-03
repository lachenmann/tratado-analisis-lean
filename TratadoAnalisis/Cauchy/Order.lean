import TratadoAnalisis.Cauchy.Inverse

/-!
# Orden de Cauchy (§9.8)

La comparación con tolerancias desciende al cociente conjuntista.
La extracción de una separación eventual para clases distintas usa el
tercero excluido como hipótesis explícita.
-/

namespace TratadoAnalisis.Cauchy

universe u
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion Integers.Order
open RationalSequences SequenceOperations CauchySequences RationalConvergence RationalDistance
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.Signs
open Rationals.OrderDefinition Rationals.TotalOrder Rationals.NoSupremumSqrtTwo
open Rationals.Trichotomy Rationals.AbsoluteValue
open Rationals.StrictOrder Rationals.DifferenceOrder

/-- Comparación asintótica de representantes con tolerancia racional (§9.8.1). -/
def AsymptoticLE (a b : RationalCauchySequence.{u}) : Prop :=
  ∀ e : ZFSet.{u}, e ∈ rationalsTA → RatLT ratZero e →
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
      ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
        ∀ x y s : ZFSet.{u}, SequenceValue a.val n x → SequenceValue b.val n y →
          RatAdd y e s → RatLT x s

theorem asymptoticLE_refl (a : RationalCauchySequence.{u}) : AsymptoticLE a a := by
  intro e he hep
  refine ⟨∅, omegaTA_isInductive.1, ?_⟩
  intro n hn _ x y s hx hy hs
  have ha := cauchySequences_subset a.property
  have heq := sequenceValue_unique ha hn hx hy
  subst x
  have hyQ := sequenceValue_mem ha hy
  exact ratLT_add_left_local ratZero_mem_rationalsTA he hyQ hep (ratAdd_zero_right_rel hyQ) hs

theorem asymptoticLE_trans {a b c : RationalCauchySequence.{u}}
    (hab : AsymptoticLE a b) (hbc : AsymptoticLE b c) : AsymptoticLE a c := by
  intro e he hep
  obtain ⟨d, hd, hdp, hdouble⟩ := positive_half he hep
  obtain ⟨N, hN, habTail⟩ := hab d hd hdp
  obtain ⟨M, hM, hbcTail⟩ := hbc d hd hdp
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  refine ⟨K, hK, ?_⟩
  intro n hn hKn x z s hx hz hs
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hzQ := sequenceValue_mem (cauchySequences_subset c.property) hz
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique (cauchySequences_subset b.property) hn
  obtain ⟨u, huQ, hu⟩ := ratAdd_exists hyQ hd
  obtain ⟨v, hvQ, hv⟩ := ratAdd_exists hzQ hd
  obtain ⟨t, htQ, ht⟩ := ratAdd_exists hvQ hd
  have hxu := habTail n hn (tail_index_trans hNK hKn) x y u hx hy hu
  have hyv := hbcTail n hn (tail_index_trans hMK hKn) y z v hy hz hv
  have hut := ratLT_add_right_local hyQ hvQ hd hyv hu ht
  have hxt := ratLT_of_lt_of_le_local hxQ huQ htQ hxu hut.1
  have hts := ratAdd_assoc hzQ hd hd hv ht hdouble hs
  rw [hts] at hxt
  exact hxt

theorem asymptoticLE_of_equivalent {a b : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) : AsymptoticLE a b := by
  intro e he hep
  obtain ⟨N, hN, ht⟩ := (cauchyEquivalent_iff_close a b).mp hab e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x y s hx hy hs
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hyQ := sequenceValue_mem (cauchySequences_subset b.property) hy
  obtain ⟨lo, hi, _, hhi, _, hxi⟩ :=
    (withinDistance_iff_window hxQ hyQ he hep).mp (ht n hn hNn x y hx hy)
  have heq := RatAdd_unique hyQ he hhi hs
  rw [heq] at hxi
  exact hxi

theorem asymptoticLE_antisymm_iff {a b : RationalCauchySequence.{u}} :
    (AsymptoticLE a b ∧ AsymptoticLE b a) ↔ CauchyEquivalent a b := by
  constructor
  · rintro ⟨hab, hba⟩
    apply (cauchyEquivalent_iff_close a b).mpr
    intro e he hep
    obtain ⟨N, hN, habTail⟩ := hab e he hep
    obtain ⟨M, hM, hbaTail⟩ := hba e he hep
    obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
    refine ⟨K, hK, ?_⟩
    intro n hn hKn x y hx hy
    have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
    have hyQ := sequenceValue_mem (cauchySequences_subset b.property) hy
    obtain ⟨s, _, hs⟩ := ratAdd_exists hyQ he
    obtain ⟨t, _, ht⟩ := ratAdd_exists hxQ he
    obtain ⟨lo, hloQ, hlo⟩ := ratSub_exists hyQ he
    have hxs := habTail n hn (tail_index_trans hNK hKn) x y s hx hy hs
    have hyt := hbaTail n hn (tail_index_trans hMK hKn) y x t hy hx ht
    have hlox := ratLT_add_cancel_right_local hloQ hxQ he
      (ratSub_add_cancel hyQ he hlo) ht hyt
    exact (withinDistance_iff_window hxQ hyQ he hep).mpr ⟨lo, s, hlo, hs, hlox, hxs⟩
  · intro hab
    exact ⟨asymptoticLE_of_equivalent hab, asymptoticLE_of_equivalent (cauchyEquivalent_symm hab)⟩

theorem asymptoticLE_congr {a a' b b' : RationalCauchySequence.{u}}
    (haa' : CauchyEquivalent a a') (hbb' : CauchyEquivalent b b') :
    AsymptoticLE a b ↔ AsymptoticLE a' b' := by
  constructor
  · intro hab
    exact asymptoticLE_trans
      (asymptoticLE_trans (asymptoticLE_of_equivalent (cauchyEquivalent_symm haa')) hab)
      (asymptoticLE_of_equivalent hbb')
  · intro hab
    exact asymptoticLE_trans
      (asymptoticLE_trans (asymptoticLE_of_equivalent haa') hab)
      (asymptoticLE_of_equivalent (cauchyEquivalent_symm hbb'))

/-! ## Signo eventual y margen estricto -/

/-- Todos los valores de una cola superan una cota racional positiva. -/
def EventualPositiveMargin (q : ZFSet.{u}) : Prop :=
  ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ x : ZFSet.{u}, SequenceValue q n x → RatLT d x

/-- Los opuestos de todos los valores de una cola superan una cota racional positiva. -/
def EventualNegativeMargin (q : ZFSet.{u}) : Prop :=
  ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ x nx : ZFSet.{u}, SequenceValue q n x → RatNeg x nx → RatLT d nx

private theorem positive_margin_of_close {x y r d : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (hd : d ∈ rationalsTA)
    (h0d : RatLT ratZero d) (hdy : RatLT d y)
    (hclose : WithinDistance x y d) (habs : RatAbs x r) (hdr : RatLT d r) : RatLT d x := by
  obtain ⟨lo, hi, hlo, _, hlox, _⟩ := (withinDistance_iff_window hx hy hd h0d).mp hclose
  have hloQ := ratSub_value_mem hlo
  have h0lo := ratSub_positive hy hd hdy hlo
  -- La ventana está por encima de cero, así que un término de signo opuesto queda fuera.
  have h0x := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA hloQ hx h0lo hlox.1
  exact (ratAbs_of_nonnegative habs h0x.1) ▸ hdr

/-- Una cola de oscilación menor que su separación de cero mantiene un signo (§9.8.3). -/
theorem eventual_sign_dichotomy {q : ZFSet.{u}} (hq : RationalCauchy q)
    (hsep : EventuallySeparatedFromZero q) : EventualPositiveMargin q ∨ EventualNegativeMargin q := by
  obtain ⟨d, hd, h0d, N, hN, hsepTail⟩ := hsep
  obtain ⟨M, hM, hcTail⟩ := hq.2 d hd h0d
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hq.1 hK
  obtain ⟨r, habsY, _⟩ := ratAbs_exists_unique hyQ
  have hdr := hsepTail K hK hNK y r hy habsY
  rcases TA_PRO_00172_rational_trichotomy ratZero_mem_rationalsTA hyQ with hpos | heq | hneg
  · have hdy : RatLT d y := (ratAbs_of_nonnegative habsY hpos.1) ▸ hdr
    left
    refine ⟨d, hd, h0d, K, hK, ?_⟩
    intro n hn hKn x hx
    obtain ⟨ax, hax, _⟩ := ratAbs_exists_unique (sequenceValue_mem hq.1 hx)
    exact positive_margin_of_close (sequenceValue_mem hq.1 hx) hyQ hd h0d hdy
      (hcTail n K hn hK (tail_index_trans hMK hKn) hMK x y hx hy) hax
      (hsepTail n hn (tail_index_trans hNK hKn) x ax hx hax)
  · have er := (ratAbs_zero_iff habsY).mpr heq.symm
    have hbad := h0d.2 (ratLE_antisymm ratZero_mem_rationalsTA hd h0d.1 (er ▸ hdr.1))
    exact hbad.elim
  · obtain ⟨ny, hnyQ, hny⟩ := ratNeg_exists hyQ
    have hdny : RatLT d ny := (ratAbs_of_nonpositive hny habsY hneg.1) ▸ hdr
    right
    refine ⟨d, hd, h0d, K, hK, ?_⟩
    intro n hn hKn x nx hx hnx
    have hxQ := sequenceValue_mem hq.1 hx
    have hnxQ := funcFoundational_value_mem ratNegGraph_isFunc hnx
    obtain ⟨ax, hax, _⟩ := ratAbs_exists_unique hxQ
    obtain ⟨anx, hanx, _⟩ := ratAbs_exists_unique hnxQ
    have eabs := ratAbs_neg hnx hax hanx
    have hdanx : RatLT d anx := eabs ▸ hsepTail n hn (tail_index_trans hNK hKn) x ax hx hax
    exact positive_margin_of_close hnxQ hnyQ hd h0d hdny
      (withinDistance_neg_pair hnx hny (hcTail n K hn hK (tail_index_trans hMK hKn) hMK x y hx hy)) hanx hdanx

/-- Las colas con margen positivo y negativo no pueden coexistir. -/
theorem eventual_sign_margins_disjoint {q : ZFSet.{u}} (hq : q ∈ rationalSequences)
    (hp : EventualPositiveMargin q) (hn : EventualNegativeMargin q) : False := by
  obtain ⟨d, hd, hdpos, N, hN, hptail⟩ := hp
  obtain ⟨e, he, hepos, M, hM, hntail⟩ := hn
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique hq hK
  obtain ⟨nx, hnxQ, hnx⟩ := ratNeg_exists hxQ
  have h0x := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA hd hxQ hdpos
    (hptail K hK hNK x hx).1
  have h0nx := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA he hnxQ hepos
    (hntail K hK hMK x nx hx hnx).1
  have hnx0 := ratNeg_le_reverse ratZero_mem_rationalsTA hxQ ratNeg_zero hnx h0x.1
  exact h0nx.2 (ratLE_antisymm ratZero_mem_rationalsTA hnxQ h0nx.1 hnx0)

/-- En una cola, sumar un mismo margen positivo al primer representante aún deja orden estricto. -/
def EventualStrictMargin (a b : RationalCauchySequence.{u}) : Prop :=
  ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ x y s : ZFSet.{u}, SequenceValue a.val n x → SequenceValue b.val n y → RatAdd x d s → RatLT s y

theorem margin_of_positive_difference (a b : RationalCauchySequence.{u})
    (h : EventualPositiveMargin (seqSub b.val a.val)) : EventualStrictMargin a b := by
  obtain ⟨d, hd, h0d, N, hN, ht⟩ := h
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  refine ⟨d, hd, h0d, N, hN, ?_⟩
  intro n hn hNn x y s hx hy hs
  have hxQ := sequenceValue_mem ha hx
  have hyQ := sequenceValue_mem hb hy
  obtain ⟨z, hzQ, hz⟩ := ratSub_exists hyQ hxQ
  have hv := (seqSub_value_iff hb ha hn hy hx hzQ).mpr hz
  exact ratLT_add_left_local hd hzQ hxQ (ht n hn hNn z hv) hs
    (ratAdd_comm_rel hzQ hxQ (ratSub_add_cancel hyQ hxQ hz))

theorem margin_reverse_of_negative_difference (a b : RationalCauchySequence.{u})
    (h : EventualNegativeMargin (seqSub b.val a.val)) : EventualStrictMargin b a := by
  obtain ⟨d, hd, h0d, N, hN, ht⟩ := h
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  refine ⟨d, hd, h0d, N, hN, ?_⟩
  intro n hn hNn y x s hy hx hs
  have hxQ := sequenceValue_mem ha hx
  have hyQ := sequenceValue_mem hb hy
  obtain ⟨z, hzQ, hz⟩ := ratSub_exists hyQ hxQ
  obtain ⟨w, hwQ, hw⟩ := ratSub_exists hxQ hyQ
  have hv := (seqSub_value_iff hb ha hn hy hx hzQ).mpr hz
  have hnz := ratSub_reverse_neg hyQ hxQ hz hw
  exact ratLT_add_left_local hd hwQ hyQ (ht n hn hNn z w hv hnz) hs
    (ratAdd_comm_rel hwQ hyQ (ratSub_add_cancel hxQ hyQ hw))

theorem eventualStrictMargin_or_reverse_of_not_equivalent
    (em : ∀ p : Prop, p ∨ ¬p) {a b : RationalCauchySequence.{u}}
    (h : ¬ CauchyEquivalent a b) : EventualStrictMargin a b ∨ EventualStrictMargin b a := by
  let q := b.sub a
  have hcq := TA_DEF_00111_mem_cauchySequences_iff.mp q.property
  have hq : CauchyQuotient.ofSequence q ≠ CauchyQuotient.zero := by
    intro he
    have hba : CauchyEquivalent b a := (CauchyQuotient.ofSequence_eq_zero_iff q).mp he
    exact h (cauchyEquivalent_symm hba)
  have hsep := eventuallySeparatedFromZero_of_ne_zero em q hq
  rcases eventual_sign_dichotomy hcq hsep with hpos | hneg
  · exact Or.inl (margin_of_positive_difference a b hpos)
  · exact Or.inr (margin_reverse_of_negative_difference a b hneg)


/-- Un margen eventual implica la comparación asintótica en ese sentido. -/
theorem asymptoticLE_of_eventualStrictMargin {a b : RationalCauchySequence.{u}}
    (h : EventualStrictMargin a b) : AsymptoticLE a b := by
  obtain ⟨d, hd, hdpos, N, hN, htail⟩ := h
  intro e he hepos
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x y s hx hy hsum
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hyQ := sequenceValue_mem (cauchySequences_subset b.property) hy
  obtain ⟨t, htQ, ht⟩ := ratAdd_exists hxQ hd
  have hxt := ratLT_add_left_local ratZero_mem_rationalsTA hd hxQ hdpos
    (ratAdd_zero_right_rel hxQ) ht
  have hxy := ratLT_of_lt_of_le_local hxQ htQ hyQ hxt (htail n hn hNn x y t hx hy ht).1
  have hys := ratLT_add_left_local ratZero_mem_rationalsTA he hyQ hepos
    (ratAdd_zero_right_rel hyQ) hsum
  exact ratLT_of_lt_of_le_local hxQ hyQ (funcFoundational_value_mem ratAddGraph_isFunc hsum)
    hxy hys.1

private theorem not_asymptoticLE_reverse_of_eventualStrictMargin {a b : RationalCauchySequence.{u}}
    (h : EventualStrictMargin a b) : ¬ AsymptoticLE b a := by
  obtain ⟨d, hd, hdpos, N, hN, htail⟩ := h
  intro hrev
  obtain ⟨M, hM, hrevTail⟩ := hrev d hd hdpos
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique (cauchySequences_subset a.property) hK
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique (cauchySequences_subset b.property) hK
  obtain ⟨s, hsQ, hsum⟩ := ratAdd_exists hxQ hd
  have hsy := htail K hK hNK x y s hx hy hsum
  have hys := hrevTail K hK hMK y x s hy hx hsum
  exact hsy.2 (ratLE_antisymm hsQ hyQ hsy.1 hys.1)

/-! ## Orden sobre las clases -/

namespace CauchyQuotient

/-- Orden de Cauchy, mediante representantes locales (§9.8.4). -/
def le (x y : CauchyQuotient.{u}) : Prop :=
  ∃ a b : RationalCauchySequence.{u}, ofSequence a = x ∧ ofSequence b = y ∧ AsymptoticLE a b

theorem ofSequence_le_iff {a b : RationalCauchySequence.{u}} :
    (ofSequence a).le (ofSequence b) ↔ AsymptoticLE a b := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    exact (asymptoticLE_congr (ofSequence_eq_iff.mp ha) (ofSequence_eq_iff.mp hb)).mp h
  · intro h
    exact ⟨a, b, rfl, rfl, h⟩

theorem le_refl (x : CauchyQuotient.{u}) : x.le x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  exact ofSequence_le_iff.mpr (asymptoticLE_refl a)

theorem le_antisymm {x y : CauchyQuotient.{u}} (hxy : x.le y) (hyx : y.le x) : x = y := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  exact ofSequence_eq_iff.mpr (asymptoticLE_antisymm_iff.mp
    ⟨ofSequence_le_iff.mp hxy, ofSequence_le_iff.mp hyx⟩)

theorem le_trans {x y z : CauchyQuotient.{u}} (hxy : x.le y) (hyz : y.le z) : x.le z := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  obtain ⟨c, rfl⟩ := ofSequence_surjective z
  exact ofSequence_le_iff.mpr (asymptoticLE_trans (ofSequence_le_iff.mp hxy) (ofSequence_le_iff.mp hyz))

theorem le_total (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) : x.le y ∨ y.le x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  rcases em (CauchyEquivalent a b) with hab | hab
  · exact Or.inl (ofSequence_le_iff.mpr (asymptoticLE_antisymm_iff.mpr hab).1)
  · rcases eventualStrictMargin_or_reverse_of_not_equivalent em hab with h | h
    · exact Or.inl (ofSequence_le_iff.mpr (asymptoticLE_of_eventualStrictMargin h))
    · exact Or.inr (ofSequence_le_iff.mpr (asymptoticLE_of_eventualStrictMargin h))

/-- Paquete de orden total (§9.8.5). Solo la totalidad toma tercero excluido. -/
theorem total_order_package (em : ∀ p : Prop, p ∨ ¬p) :
    (∀ x : CauchyQuotient.{u}, x.le x) ∧
      (∀ x y : CauchyQuotient.{u}, x.le y → y.le x → x = y) ∧
      (∀ x y z : CauchyQuotient.{u}, x.le y → y.le z → x.le z) ∧
      (∀ x y : CauchyQuotient.{u}, x.le y ∨ y.le x) :=
  ⟨le_refl, fun _ _ => le_antisymm, fun _ _ _ => le_trans, le_total em⟩

/-- Parte estricta del orden de Cauchy. -/
def lt (x y : CauchyQuotient.{u}) : Prop :=
  x.le y ∧ x ≠ y

/-- Un margen positivo eventual da orden estricto. -/
theorem ofSequence_lt_of_eventualStrictMargin {a b : RationalCauchySequence.{u}}
    (h : EventualStrictMargin a b) : (ofSequence a).lt (ofSequence b) := by
  refine ⟨ofSequence_le_iff.mpr (asymptoticLE_of_eventualStrictMargin h), ?_⟩
  intro he
  exact not_asymptoticLE_reverse_of_eventualStrictMargin h
    (asymptoticLE_antisymm_iff.mpr (ofSequence_eq_iff.mp he)).2

/-- Criterio de separación eventual para el orden estricto (§9.8.6). -/
theorem ofSequence_lt_iff_eventualStrictMargin (em : ∀ p : Prop, p ∨ ¬p)
    {a b : RationalCauchySequence.{u}} :
    (ofSequence a).lt (ofSequence b) ↔ EventualStrictMargin a b := by
  constructor
  · rintro ⟨hab, hne⟩
    have hnot : ¬ CauchyEquivalent a b := fun h => hne (ofSequence_eq_iff.mpr h)
    rcases eventualStrictMargin_or_reverse_of_not_equivalent em hnot with h | h
    · exact h
    · exact (not_asymptoticLE_reverse_of_eventualStrictMargin h (ofSequence_le_iff.mp hab)).elim
  · exact ofSequence_lt_of_eventualStrictMargin

end CauchyQuotient

end TratadoAnalisis.Cauchy
