import TratadoAnalisis.Cauchy.Convergence

/-!
# Completitud secuencial del cuerpo de Cauchy (§10.4.5–§10.4.8)

Cada representante racional, incrustado término a término, converge a su
clase. Este hecho y la cota de aproximación de la diagonal dan el límite.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Integers.Order
open RationalSequences RationalConvergence CauchySequences
open Rationals.Construction Rationals.Additive Rationals.TotalOrder
open Foundations.RelationalFunctions

private def EmbeddedValue (q n x : ZFSet.{u}) : Prop :=
  ∃ (r : ZFSet.{u}) (hr : r ∈ rationalsTA), SequenceValue q n r ∧ x = (rationalEmbedding r hr).val

/-- Composición conjuntista de una sucesión racional con la incrustación. -/
def embeddedRationalSequence (q : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation omegaTA cauchyQuotientTA (EmbeddedValue q)

theorem embeddedRationalSequence_mem {q : ZFSet.{u}} (hq : q ∈ rationalSequences) :
    embeddedRationalSequence q ∈ cauchyRealSequences := by
  apply functionOfRelation_mem
  intro n hn
  obtain ⟨r, ⟨hr, hv⟩, _⟩ := sequenceValue_exists_unique hq hn
  refine ⟨(rationalEmbedding r hr).val, ⟨(rationalEmbedding r hr).property, r, hr, hv, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨s, hs, hsv, ex⟩ := hx.2
  have es := sequenceValue_unique hq hn hsv hv
  subst s
  exact ex

theorem embeddedRationalSequence_value_iff {q n x : ZFSet.{u}} (hn : n ∈ omegaTA) :
    CauchyRealSequenceValue (embeddedRationalSequence q) n x ↔
      ∃ (r : ZFSet.{u}) (hr : r ∈ rationalsTA),
        SequenceValue q n r ∧ x = (rationalEmbedding r hr).val := by
  constructor
  · intro h
    exact (functionOfRelation_value_iff.mp h).2.2
  · rintro ⟨r, hr, hv, rfl⟩
    exact functionOfRelation_value_iff.mpr ⟨hn, (rationalEmbedding r hr).property, r, hr, hv, rfl⟩

/-- Los términos racionales de una cola, una vez incrustados, están cerca de su clase. -/
theorem representative_eventual_close (em : ∀ p : Prop, p ∨ ¬p)
    (q : RationalCauchySequence.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (h0e : RatLT ratZero e) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ (r : ZFSet.{u}) (hr : r ∈ rationalsTA), SequenceValue q.val n r →
        WithinClassDistance (rationalEmbedding r hr) (CauchyQuotient.ofSequence q) (rationalEmbedding e he) := by
  have hcq := TA_DEF_00111_mem_cauchySequences_iff.mp q.property
  obtain ⟨d, hd, h0d, hdouble⟩ := positive_half he h0e
  obtain ⟨N, hN, htail⟩ := hcq.2 d hd h0d
  refine ⟨N, hN, ?_⟩
  intro n hn hNn r hr hrv
  exact withinClassDistance_symm em (rationalApproximationWithin_of_tail em q hr hd he h0d hdouble hN
    (fun m hm hNm v hv => htail m n hm hn hNm hNn v r hv hrv))

/-- Un representante racional incrustado término a término converge a su clase (§10.4.5). -/
theorem embeddedRationalSequence_converges (em : ∀ p : Prop, p ∨ ¬p) (q : RationalCauchySequence.{u}) :
    ConvergesInQuotient (embeddedRationalSequence q.val) (CauchyQuotient.ofSequence q) := by
  apply (convergesInQuotient_iff_rational em).mpr
  refine ⟨embeddedRationalSequence_mem (cauchySequences_subset q.property), ?_⟩
  intro e he h0e
  obtain ⟨N, hN, ht⟩ := representative_eventual_close em q he h0e
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x hx
  obtain ⟨r, hr, hrv, hxr⟩ := (embeddedRationalSequence_value_iff hn).mp hx
  have heq : x = rationalEmbedding r hr := Subtype.ext hxr
  rw [heq]
  exact ht n hn hNn r hr hrv

/-- La diagonal determina un límite en el propio cociente (§10.4.6). -/
theorem converges_to_diagCClass (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}}
    (hs : IsCauchyInQuotient s) : ConvergesInQuotient s (diagCClass em hs) := by
  let q : RationalCauchySequence.{u} := ⟨diagC em s, diagC_mem_cauchySequences em hs⟩
  change ConvergesInQuotient s (CauchyQuotient.ofSequence q)
  have hq := cauchySequences_subset q.property
  have hrep := ((convergesInQuotient_iff_rational em).mp (embeddedRationalSequence_converges em q)).2
  apply (convergesInQuotient_iff_rational em).mpr
  refine ⟨hs.1, ?_⟩
  intro e he h0e
  obtain ⟨d, hd, h0d, hdouble⟩ := positive_half he h0e
  obtain ⟨N₀, hN₀, hscale⟩ := rationalScale_eventually_lt hd h0d
  obtain ⟨N₁, hN₁, hrepTail⟩ := hrep d hd h0d
  obtain ⟨N, hN, hN₀N, hN₁N⟩ := common_upper_index hN₀ hN₁
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x hx
  obtain ⟨r, ⟨hr, hrv⟩, _⟩ := sequenceValue_exists_unique hq hn
  obtain ⟨δ, ⟨_, hδv⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hn
  obtain ⟨hδ, _, happ⟩ := diagC_approximation em hs.1 hn hx hδv hrv
  have hδd := (rationalEmbedding_lt_iff em δ d hδ hd).mp
    (hscale n hn (tail_index_trans hN₀N hNn) δ hδv)
  have hhalf : WithinClassDistance x (rationalEmbedding r hr) (rationalEmbedding d hd) :=
    withinClassDistance_mono happ hδd
  have hrepClose := hrepTail n hn (tail_index_trans hN₁N hNn) (rationalEmbedding r hr)
    ((embeddedRationalSequence_value_iff hn).mpr ⟨r, hr, hrv, rfl⟩)
  have htotal := withinClassDistance_triangle em hhalf hrepClose
  rwa [rationalEmbedding_add hd hd he hdouble] at htotal

theorem diagCClass_unique (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}}
    (hs : IsCauchyInQuotient s) {L : CauchyQuotient.{u}}
    (hL : ConvergesInQuotient s L) : L = diagCClass em hs :=
  convergesInQuotient_unique em hL (converges_to_diagCClass em hs)

/-- Toda sucesión internamente de Cauchy admite un límite en el cociente (§10.4.7). -/
def CauchySequentialComplete : Prop :=
  ∀ s : ZFSet.{u}, IsCauchyInQuotient s → ∃ L : CauchyQuotient.{u}, ConvergesInQuotient s L

/-- Completitud secuencial del cuerpo de Cauchy (§10.4.8). -/
theorem cauchy_sequentially_complete (em : ∀ p : Prop, p ∨ ¬p) : CauchySequentialComplete.{u} :=
  fun _ hs => ⟨diagCClass em hs, converges_to_diagCClass em hs⟩

end TratadoAnalisis.Cauchy
