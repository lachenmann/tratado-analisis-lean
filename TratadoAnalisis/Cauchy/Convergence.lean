import TratadoAnalisis.Cauchy.Diagonal

/-!
# Convergencia en el cuerpo de Cauchy (§10.4.1–§10.4.4)

La convergencia se formula con tolerancias positivas del propio cociente.
Las escalas racionales bastan para verificarla.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Integers.Order
open RationalConvergence
open Rationals.Construction Rationals.Additive Rationals.TotalOrder

/-- Todos los valores de la cola están a distancia menor que la tolerancia. -/
def ConvergesWithin (s N : ZFSet.{u}) (L e : CauchyQuotient.{u}) : Prop :=
  ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
    ∀ x : CauchyQuotient.{u}, CauchyRealSequenceValue s n x.val → WithinClassDistance x L e

/-- Convergencia interna con tolerancias del propio cuerpo (§10.4.1). -/
def ConvergesInQuotient (s : ZFSet.{u}) (L : CauchyQuotient.{u}) : Prop :=
  s ∈ cauchyRealSequences ∧
    ∀ e : CauchyQuotient.{u}, CauchyQuotient.zero.lt e →
      ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ConvergesWithin s N L e

theorem convergesInQuotient_iff_rational (em : ∀ p : Prop, p ∨ ¬p)
    {s : ZFSet.{u}} {L : CauchyQuotient.{u}} :
    ConvergesInQuotient s L ↔ s ∈ cauchyRealSequences ∧
      ∀ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RatLT ratZero q →
        ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ConvergesWithin s N L (rationalEmbedding q hq) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    intro q hq hp
    have hpos := (rationalEmbedding_lt_iff em ratZero q ratZero_mem_rationalsTA hq).mp hp
    rw [rationalEmbedding_zero] at hpos
    exact ht (rationalEmbedding q hq) hpos
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    intro e he
    obtain ⟨q, hq, h0q, _, hqe⟩ := rational_positive_scale_below em e he
    obtain ⟨N, hN, htail⟩ := ht q hq h0q
    refine ⟨N, hN, ?_⟩
    intro n hn hNn x hx
    exact withinClassDistance_mono (htail n hn hNn x hx) hqe

private theorem positive_difference {L M : CauchyQuotient.{u}} (h : L.lt M) :
    CauchyQuotient.zero.lt (M.sub L) := by
  refine ⟨?_, ?_⟩
  · have ht := CauchyQuotient.add_le_add_right h.1 L.neg
    rw [CauchyQuotient.add_neg] at ht
    exact ht
  · intro heq
    apply h.2
    have ht := congrArg (fun t : CauchyQuotient.{u} => t.add L) heq
    simpa only [CauchyQuotient.zero_add, CauchyQuotient.sub, CauchyQuotient.add_assoc,
      CauchyQuotient.neg_add, CauchyQuotient.add_zero] using ht

theorem convergesInQuotient_unique (em : ∀ p : Prop, p ∨ ¬p)
    {s : ZFSet.{u}} {L M : CauchyQuotient.{u}}
    (hL : ConvergesInQuotient s L) (hM : ConvergesInQuotient s M) : L = M := by
  have not_lt : ∀ L M : CauchyQuotient.{u}, ConvergesInQuotient s L →
      ConvergesInQuotient s M → ¬ L.lt M := by
    intro L M hL hM hLM
    obtain ⟨q, hq, h0q, _, hqgap⟩ :=
      rational_positive_scale_below em (M.sub L) (positive_difference hLM)
    obtain ⟨d, hd, h0d, hdouble⟩ := positive_half hq h0q
    obtain ⟨N, hN, htailL⟩ := ((convergesInQuotient_iff_rational em).mp hL).2 d hd h0d
    obtain ⟨P, hP, htailM⟩ := ((convergesInQuotient_iff_rational em).mp hM).2 d hd h0d
    obtain ⟨K, hK, hNK, hPK⟩ := common_upper_index hN hP
    obtain ⟨v, ⟨hvMem, hv⟩, _⟩ := cauchyRealSequenceValue_exists_unique hL.1 hK
    let x : CauchyQuotient.{u} := ⟨v, hvMem⟩
    have hxL := htailL K hK hNK x hv
    have hxM := htailM K hK hPK x hv
    have hdist := withinClassDistance_triangle em (withinClassDistance_symm em hxM) hxL
    rw [rationalEmbedding_add hd hd hq hdouble] at hdist
    obtain ⟨a, ha, halt⟩ := hdist
    have hqa := CauchyQuotient.le_trans hqgap.1 ha.2.1
    exact halt.2 (CauchyQuotient.le_antisymm halt.1 hqa)
  rcases em (L = M) with h | h
  · exact h
  · rcases CauchyQuotient.le_total em L M with hLM | hML
    · exact (not_lt L M hL hM ⟨hLM, h⟩).elim
    · exact (not_lt M L hM hL ⟨hML, fun e => h e.symm⟩).elim

end TratadoAnalisis.Cauchy
