import TratadoAnalisis.Cauchy.BoundedSequences
import TratadoAnalisis.Rationals.Archimedean
import TratadoAnalisis.Rationals.InverseOrder

/-!
# Escala racional canónica (§10.3.1–§10.3.2)

El codominio es el cuerpo racional conjuntista. Los códigos de
Lean sirven para evaluar la fracción de numerador uno y denominador n+1.
-/

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion Integers.Order
open Integers.Construction Integers.Operations Integers.Multiplication Integers.Domain
open Rationals.IntegerPrep Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.NatEmbedding Rationals.Archimedean Rationals.Field Rationals.StrictOrder
open Rationals.OrderDefinition Rationals.TotalOrder Rationals.Signs Rationals.NoSupremumSqrtTwo
open Rationals.PositiveProducts Rationals.AbsoluteValue Rationals.InverseOrder
open RationalSequences SequenceOperations RationalConvergence RationalDistance BoundedSequences
open Foundations.RelationalFunctions

/-- Fracción racional de numerador uno y denominador n+1. -/
def rationalScale (n : Nat) : ZFSet.{u} :=
  ratClass (ZFSet.pair intOne (intPositiveForm (n + 1)))

private theorem scaleDenominator_nonzero (n : Nat) :
    (intPositiveForm (n + 1) : ZFSet.{u}) ∈ intNonzeroTA :=
  mem_intNonzeroTA_iff.mpr ⟨intPositiveForm_mem_integersTA _, intPositiveForm_ne_zero (by omega)⟩

theorem rationalScale_mem (n : Nat) : rationalScale.{u} n ∈ rationalsTA :=
  ratClass_mem_rationalsTA (mem_ratDomain_iff.mpr
    ⟨intOne, intPositiveForm (n + 1), intOne_mem_integersTA, scaleDenominator_nonzero n, rfl⟩)

theorem rationalScale_denominator_add (n : Nat) :
    RatAdd (natRational (natEncode n : ZFSet.{u})) ratOne (natRational (natEncode (n + 1))) :=
  natRational_add_nat n 1

private theorem scaleDenominator_positive (n : Nat) :
    RatLT (ratZero : ZFSet.{u}) (natRational (natEncode (n + 1))) := by
  change RatLT (natRational (natEncode 0 : ZFSet.{u})) (natRational (natEncode (n + 1)))
  apply (TA_COR_00008_natRational_strict_order_iff (natEncode_mem_omegaTA 0)
    (natEncode_mem_omegaTA (n + 1))).mp
  refine ⟨(NatLETA_natEncode_iff 0 (n + 1)).mpr (Nat.zero_le _), ?_⟩
  intro h
  have he := natEncode_injective h
  omega

theorem rationalScale_inverse (n : Nat) :
    RatInv (natRational (natEncode (n + 1) : ZFSet.{u})) (rationalScale n) := by
  exact ratInvGraph_classes (scaleDenominator_nonzero n) intOne_mem_intNonzeroTA

theorem rationalScale_positive (n : Nat) : RatLT (ratZero : ZFSet.{u}) (rationalScale n) :=
  ratInv_positive (natRational_mem (natEncode_mem_omegaTA (n + 1)))
    (rationalScale_inverse n) (scaleDenominator_positive n)

/-- Triple conjuntista que evalúa la escala en cada natural. -/
def rationalScaleSequence : ZFSet.{u} :=
  functionOfRelation omegaTA rationalsTA (fun N e =>
    ∃ k : Nat, N = natEncode k ∧ e = rationalScale k)

theorem rationalScaleSequence_mem : (rationalScaleSequence : ZFSet.{u}) ∈ rationalSequences := by
  apply functionOfRelation_mem
  intro N hN
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hN
  refine ⟨rationalScale k, ⟨rationalScale_mem k, k, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, l, hkl, rfl⟩
  rw [natEncode_injective hkl]

theorem rationalScaleSequence_value_iff (k : Nat) {e : ZFSet.{u}} :
    SequenceValue rationalScaleSequence (natEncode k) e ↔ e = rationalScale k := by
  constructor
  · intro h
    obtain ⟨_, _, l, hkl, rfl⟩ := functionOfRelation_value_iff.mp h
    rw [natEncode_injective hkl]
  · rintro rfl
    exact functionOfRelation_value_iff.mpr
      ⟨natEncode_mem_omegaTA k, rationalScale_mem k, k, rfl, rfl⟩

theorem rationalScaleSequence_positive {n e : ZFSet.{u}}
    (h : SequenceValue rationalScaleSequence n e) : RatLT ratZero e := by
  obtain ⟨_, _, k, _, rfl⟩ := functionOfRelation_value_iff.mp h
  exact rationalScale_positive k

theorem rationalScale_nat_eventually_lt {d : ZFSet.{u}}
    (hd : d ∈ rationalsTA) (h0d : RatLT ratZero d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → RatLT (rationalScale n) d := by
  have hdNZ := mem_ratNonzeroTA_iff.mpr ⟨hd, fun h => h0d.2 h.symm⟩
  obtain ⟨i, hiNZ, hi, hdi, _⟩ := exists_inverse_of_mem_ratNonzeroTA hdNZ
  have hiQ := (mem_ratNonzeroTA_iff.mp hiNZ).1
  have h0i := ratInv_positive hd hi h0d
  obtain ⟨N, hN, hiN⟩ := TA_THM_00031_rational_archimedean hiQ
  obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hN
  refine ⟨M, ?_⟩
  intro n hMn
  have hDenQ := natRational_mem (natEncode_mem_omegaTA (n + 1) : (natEncode (n + 1) : ZFSet.{u}) ∈ omegaTA)
  have hMQ := natRational_mem (natEncode_mem_omegaTA M : (natEncode M : ZFSet.{u}) ∈ omegaTA)
  have hMle := (TA_COR_00008_natRational_order_iff (natEncode_mem_omegaTA M)
    (natEncode_mem_omegaTA (n + 1))).mp ((NatLETA_natEncode_iff M (n + 1)).mpr (by omega))
  have hiDen := ratLT_of_lt_of_le_local hiQ hMQ hDenQ hiN hMle
  obtain ⟨j, hjNZ, hInvI, _, hji⟩ := exists_inverse_of_mem_ratNonzeroTA hiNZ
  have hd_eq_j := ratMul_cancel_right_of_nonzero hd (mem_ratNonzeroTA_iff.mp hjNZ).1
    hiQ (mem_ratNonzeroTA_iff.mp hiNZ).2 hdi hji rfl
  have hiInv : RatInv i d := hd_eq_j.symm ▸ hInvI
  exact (TA_LEM_00020_clause7_positive_inv_order hiQ hDenQ h0i hiDen hiInv
    (rationalScale_inverse n)).2

theorem rationalScale_eventually_lt {d : ZFSet.{u}}
    (hd : d ∈ rationalsTA) (h0d : RatLT ratZero d) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ e : ZFSet.{u}, SequenceValue rationalScaleSequence n e → RatLT e d := by
  obtain ⟨M, ht⟩ := rationalScale_nat_eventually_lt hd h0d
  refine ⟨natEncode M, natEncode_mem_omegaTA M, ?_⟩
  intro n hn hMn e he
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  have heq := (rationalScaleSequence_value_iff k).mp he
  rw [heq]
  exact ht k ((NatLETA_natEncode_iff M k).mp hMn)

theorem rationalScaleSequence_converges_zero :
    RationalConverges (rationalScaleSequence : ZFSet.{u}) ratZero := by
  refine ⟨rationalScaleSequence_mem, ratZero_mem_rationalsTA, ?_⟩
  intro d hd h0d
  obtain ⟨N, hN, ht⟩ := rationalScale_eventually_lt hd h0d
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x hx
  have hxQ := sequenceValue_mem rationalScaleSequence_mem hx
  obtain ⟨a, ha, _⟩ := ratAbs_exists_unique hxQ
  have heq := ratAbs_of_nonnegative ha (rationalScaleSequence_positive hx).1
  rw [heq] at ha
  exact ⟨x, (distance_zero_right_iff_abs hxQ).mpr ha, ht n hn hNn x hx⟩

end TratadoAnalisis.Cauchy
