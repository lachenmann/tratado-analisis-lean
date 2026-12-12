import TratadoAnalisis.Cauchy.Equivalence
import TratadoAnalisis.Dedekind.Definition

/-! §11.1.3 por acotación racional, sin densidad del cociente ni tercero excluido. -/
namespace TratadoAnalisis.Comparison

universe u
open Integers.Order Cauchy Cauchy.BoundedSequences Cauchy.CauchySequences Cauchy.RationalSequences
open Cauchy.RationalConvergence Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Rationals.AbsoluteValue Rationals.Additive Rationals.Algebra Rationals.Construction
open Rationals.Multiplicative Rationals.NoSupremumSqrtTwo Rationals.OrderDefinition
open Rationals.Signs Rationals.StrictOrder Rationals.TotalOrder Dedekind.Definition

/-- 11.1.1. Separación en ℚ mediante la evaluación del triple a. -/
def lower (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ d ∈ rationalsTA, RatLT ratZero d ∧
    ∃ N ∈ omegaTA, ∀ n ∈ omegaTA, NatLETA N n →
      ∀ y s : ZFSet.{u}, SequenceValue a n y → RatAdd q d s → RatLT s y) rationalsTA

/-- Basta que la sucesión racional esté acotada para obtener una cortadura. -/
theorem lower_of_bounded {a : ZFSet.{u}} (ha : RationalBounded a) :
    lower a ∈ dedekindCutsTA := by
  obtain ⟨ha, B, hB, _, bound⟩ := ha
  obtain ⟨b, hb, hneg⟩ := ratNeg_exists hB
  have limits : ∀ n ∈ omegaTA, ∀ y, SequenceValue a n y → RatLE b y ∧ RatLE y B := by
    intro n hn y hy
    have hyQ := sequenceValue_mem ha hy
    obtain ⟨v, hv, _⟩ := ratAbs_exists_unique hyQ
    obtain ⟨z, hz, hny⟩ := ratNeg_exists hyQ
    obtain ⟨h₁, h₂⟩ := (ratAbs_upper_iff hny hv hB).mp (bound n hn y v hy hv)
    exact ⟨ratNeg_le_reverse hz hB (ratNeg_symm_rel hyQ hny) hneg h₂, h₁⟩
  apply TA_PRO_00079_mem_dedekindCuts_iff.mpr
  refine ⟨fun _ h => (ZFSet.mem_sep.mp h).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hsub⟩ := ratSub_exists hb ratOne_mem_rationalsTA
    obtain ⟨d, hd, hp, hdd⟩ := positive_half (ratOne_mem_rationalsTA :
      (ratOne : ZFSet.{u}) ∈ rationalsTA) ratZero_lt_one
    have hlt := ratLT_add_left_local ratZero_mem_rationalsTA hd hd hp
      (ratAdd_zero_right_rel hd) hdd
    have hm : q ∈ lower a := by
      refine ZFSet.mem_sep.mpr ⟨hq, d, hd, hp, _, natEncode_mem_omegaTA 0, ?_⟩
      intro n hn _ y s hy hs
      exact ratLT_of_lt_of_le_local (funcFoundational_value_mem ratAddGraph_isFunc hs)
        hb (sequenceValue_mem ha hy) (ratLT_add_left_local hd ratOne_mem_rationalsTA hq hlt hs
          (ratSub_add_cancel hb ratOne_mem_rationalsTA hsub)) (limits n hn y hy).1
    exact fun h => ZFSet.notMem_empty q (h ▸ hm)
  · intro h
    have hm : B ∈ lower a := h.symm ▸ hB
    obtain ⟨_, d, hd, hp, N, hN, ht⟩ := ZFSet.mem_sep.mp hm
    obtain ⟨y, ⟨hy, hv⟩, _⟩ := sequenceValue_exists_unique ha hN
    obtain ⟨s, hs, hadd⟩ := ratAdd_exists hB hd
    have hlt := ratLE_lt_trans hB hs hy
      (ratLT_add_left_local ratZero_mem_rationalsTA hd hB hp (ratAdd_zero_right_rel hB) hadd).1
      (ht N hN (natLE_refl_local hN) y s hv hadd)
    exact hlt.2 (ratLE_antisymm hB hy hlt.1 (limits N hN y hv).2)
  · intro r hr q hq hqr
    obtain ⟨hrQ, d, hd, hp, N, hN, ht⟩ := ZFSet.mem_sep.mp hr
    obtain ⟨z, hz, hadd⟩ := ratAdd_exists hrQ hd
    refine ZFSet.mem_sep.mpr ⟨hq, d, hd, hp, N, hN, ?_⟩
    intro n hn hle y s hy hs
    exact ratLE_lt_trans (funcFoundational_value_mem ratAddGraph_isFunc hs) hz
      (sequenceValue_mem ha hy) (ratLT_add_right_local hq hrQ hd hqr hs hadd).1
      (ht n hn hle y z hy hadd)
  · intro r hr
    obtain ⟨hrQ, d, hd, hp, N, hN, ht⟩ := ZFSet.mem_sep.mp hr
    obtain ⟨e, he, hepos, hee⟩ := positive_half hd hp
    obtain ⟨s, hs, hadd⟩ := ratAdd_exists hrQ he
    refine ⟨s, ZFSet.mem_sep.mpr ⟨hs, e, he, hepos, N, hN, ?_⟩,
      ratLT_add_left_local ratZero_mem_rationalsTA he hrQ hepos (ratAdd_zero_right_rel hrQ) hadd⟩
    intro n hn hle y t hy ht'
    obtain ⟨z, _, hz⟩ := ratAdd_exists hrQ hd
    rw [ratAdd_assoc hrQ he he hadd ht' hee hz]
    exact ht n hn hle y z hy hz

theorem lower_mem (a : RationalCauchySequence.{u}) : lower a.val ∈ dedekindCutsTA :=
  lower_of_bounded (TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp a.property))

end TratadoAnalisis.Comparison
