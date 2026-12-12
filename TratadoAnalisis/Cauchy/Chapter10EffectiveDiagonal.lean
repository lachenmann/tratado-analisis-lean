import TratadoAnalisis.Cauchy.SequentialCompleteness
import TratadoAnalisis.Cauchy.Chapter08Width
import TratadoAnalisis.Cauchy.Chapter08EffectiveModuli

/-! §§10.2–10.4. Diagonal con datos suministrados. La escala diádica permite
reutilizar el primer índice de anchura del capítulo 8. -/

namespace TratadoAnalisis.Cauchy.Chapter10EffectiveDiagonal

universe u

open Chapter08Width Chapter08FractionCodes Chapter08EffectiveModuli
open BisectionWidths RationalSequences RationalConvergence CauchySequences ConvergentIsCauchy
open Naturals.ArithmeticBridge Naturals.Foundational Naturals.Recursion Integers.Order
open Foundations.FunctionSpace Foundations.RelationalFunctions
open Rationals.Construction Rationals.Additive Rationals.ExecutableTrichotomy
open Rationals.TotalOrder Rationals.Algebra Rationals.Multiplicative Rationals.Division
open Rationals.PositiveProducts Rationals.IrrationalitySqrtTwo Rationals.NoSupremumSqrtTwo
open Rationals.SqrtTwoSet Rationals.Field

/-- Un aproximador uniforme recibe el índice exterior y la tolerancia racional. -/
def Approximates (approx : Nat → FractionCodes → FractionCodes) (s : ZFSet.{u}) : Prop :=
  ∀ (n : Nat) (e : FractionCodes), ratClassOfCodes.{u} e ∈ positiveRationals →
    ∀ x : CauchyQuotient.{u}, CauchyRealSequenceValue s (natEncode n) x.val →
      RationalApproximationWithin x (rationalEmbedding _ (ratClassOfCodes_mem e))
        _ (ratClassOfCodes_mem (approx n e))

def OuterModulus (s mu : ZFSet.{u}) : Prop :=
  s ∈ cauchyRealSequences ∧ mu ∈ functionSpace positiveRationals omegaTA ∧
    ∀ (e N : ZFSet.{u}) (he : e ∈ positiveRationals),
      FunctionValue positiveRationals omegaTA mu e N →
      CauchyRealTailWithin s N (rationalEmbedding e (mem_positiveRationals_iff.mp he).1)

theorem outer_cauchy (em : ∀ p : Prop, p ∨ ¬p) {s mu : ZFSet.{u}} (hm : OuterModulus s mu) :
    IsCauchyInQuotient s := by
  refine (isCauchyInQuotient_iff_rational em).mpr ⟨hm.1, ?_⟩
  intro e he hp
  have pos := mem_positiveRationals_iff.mpr ⟨he, hp⟩
  obtain ⟨N, ⟨hN, hv⟩, _⟩ := functionValue_exists_unique hm.2.1 pos
  exact ⟨N, hN, hm.2.2 e N pos hv⟩

def diagonalCodes (approx : Nat → FractionCodes → FractionCodes) (n : Nat) : FractionCodes :=
  approx n (dyadicFraction n)

def diagonalSequence (approx : Nat → FractionCodes → FractionCodes) : ZFSet.{u} :=
  functionOfRelation omegaTA rationalsTA (fun m q =>
    ∃ n : Nat, m = natEncode n ∧ q = ratClassOfCodes (diagonalCodes approx n))

theorem diagonalSequence_mem (approx : Nat → FractionCodes → FractionCodes) :
    diagonalSequence.{u} approx ∈ rationalSequences := by
  apply functionOfRelation_mem
  intro m hm
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hm
  refine ⟨_, ⟨ratClassOfCodes_mem (diagonalCodes approx n), n, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, k, hnk, rfl⟩
  rw [natEncode_injective hnk]

theorem diagonalCodes_spec (approx : Nat → FractionCodes → FractionCodes) :
    EvaluatesSequence (diagonalCodes approx) (diagonalSequence.{u} approx) :=
  fun n => functionOfRelation_value_iff.mpr
    ⟨natEncode_mem_omegaTA n, ratClassOfCodes_mem _, n, rfl, rfl⟩

theorem diagonal_error {s : ZFSet.{u}} {approx : Nat → FractionCodes → FractionCodes}
    (ha : Approximates approx s) (n : Nat) {x : CauchyQuotient.{u}}
    (hx : CauchyRealSequenceValue s (natEncode n) x.val) :
    RationalApproximationWithin x (rationalEmbedding _ (ratClassOfCodes_mem (dyadicFraction n)))
      _ (ratClassOfCodes_mem (diagonalCodes approx n)) := by
  obtain ⟨d, hd⟩ := bisectWidth_exists (natEncode_mem_omegaTA.{u} n)
  apply ha n _ _ x hx
  rw [dyadicFraction_eq_width n hd]
  exact mem_positiveRationals_iff.mpr ⟨bisectWidth_mem hd,
    bisectWidth_positive (natEncode_mem_omegaTA _) hd⟩

theorem diagonal_tail (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}}
    {approx : Nat → FractionCodes → FractionCodes} (ha : Approximates approx s)
    (e : FractionCodes) (he : ratClassOfCodes.{u} e ∈ positiveRationals)
    {m q : ZFSet.{u}} (hm : m ∈ omegaTA) (hle : NatLETA (natEncode (firstWidthIndex e)) m)
    {x : CauchyQuotient.{u}} (hx : CauchyRealSequenceValue s m x.val)
    (hq : SequenceValue (diagonalSequence approx) m q) :
    ∃ h : q ∈ rationalsTA, RationalApproximationWithin x
      (rationalEmbedding _ (ratClassOfCodes_mem e)) q h := by
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hm
  have eq := sequenceValue_unique (diagonalSequence_mem approx) hm hq (diagonalCodes_spec approx n)
  subst q
  obtain ⟨d, hd⟩ := bisectWidth_exists hm
  have small := (firstWidthIndex_widths_small e (mem_positiveRationals_iff.mp he).2 hm hle hd).2
  rw [← dyadicFraction_eq_width n hd] at small
  exact ⟨ratClassOfCodes_mem _, withinClassDistance_mono (diagonal_error ha n hx)
    ((rationalEmbedding_lt_iff em _ _ (ratClassOfCodes_mem _) (ratClassOfCodes_mem e)).mp small)⟩

/-- Dos errores de menos de ε/4 y una oscilación de menos de ε/2. -/
def diagonalModulusCodes (outer : FractionCodes → Nat) (e : FractionCodes) : Nat :=
  max (firstWidthIndex (halfFractionCodes (halfFractionCodes e))) (outer (halfFractionCodes e))

private theorem half_pos {e : FractionCodes} (he : ratClassOfCodes.{u} e ∈ positiveRationals) :
    ratClassOfCodes.{u} (halfFractionCodes e) ∈ positiveRationals := by
  obtain ⟨hq, hp⟩ := mem_positiveRationals_iff.mp he
  exact mem_positiveRationals_iff.mpr ⟨ratClassOfCodes_mem _,
    ratDiv_positive hq ratTwoTA_mem_rationalsTA hp ratZero_lt_two_local (halfFractionCodes_spec e)⟩

private theorem half_congr {e f : FractionCodes} (h : ratClassOfCodes.{u} e = ratClassOfCodes f) :
    ratClassOfCodes.{u} (halfFractionCodes e) = ratClassOfCodes (halfFractionCodes f) := by
  apply RatDiv_unique (ratClassOfCodes_mem e)
    (mem_ratNonzeroTA_iff.mpr ⟨ratTwoTA_mem_rationalsTA, Ne.symm ratZero_lt_two_local.2⟩)
    (halfFractionCodes_spec e)
  rw [h]
  exact halfFractionCodes_spec f

def diagonalModulus (outer : FractionCodes → Nat) : ZFSet.{u} :=
  functionOfRelation positiveRationals omegaTA (fun e N =>
    ∃ p : FractionCodes, ratClassOfCodes p = e ∧ N = natEncode (diagonalModulusCodes outer p))

theorem diagonalModulusCodes_spec (outer : FractionCodes → Nat) :
    EvaluatesModulus (diagonalModulusCodes outer) (diagonalModulus.{u} outer) :=
  fun e he => functionOfRelation_value_iff.mpr ⟨he, natEncode_mem_omegaTA _, e, rfl, rfl⟩

theorem diagonalModulus_correct (em : ∀ p : Prop, p ∨ ¬p)
    {s mu : ZFSet.{u}} {approx : Nat → FractionCodes → FractionCodes}
    {outer : FractionCodes → Nat} (ha : Approximates approx s) (hm : OuterModulus s mu)
    (ho : EvaluatesModulus outer mu) :
    IsCauchyModulus (diagonalSequence.{u} approx) (diagonalModulus outer) := by
  refine ⟨diagonalSequence_mem approx, functionOfRelation_mem ?_, ?_⟩
  · intro e he
    obtain ⟨p, rfl⟩ := exists_fractionCodes_of_mem (mem_positiveRationals_iff.mp he).1
    refine ⟨natEncode (diagonalModulusCodes outer p), ⟨natEncode_mem_omegaTA _, p, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, q, hqp, rfl⟩
    have hh := half_congr hqp.symm
    have hv := ho _ (half_pos he)
    have hq := half_pos he
    rw [hh] at hq hv
    have heq := natEncode_injective (functionValue_unique hm.2.1 hq hv (ho _ hq))
    have hw := firstWidthIndex_congr (half_congr hh)
      (mem_positiveRationals_iff.mp (half_pos (half_pos he))).2
    rw [diagonalModulusCodes, diagonalModulusCodes, ← heq, ← hw]
  · intro e N he hv
    obtain ⟨_, _, p, hp, rfl⟩ := functionOfRelation_value_iff.mp hv
    subst e
    have hh := half_pos he
    have hq := half_pos hh
    have hw := (NatLETA_natEncode_iff.{u} _ (diagonalModulusCodes outer p)).mpr
      (Nat.le_max_left (firstWidthIndex (halfFractionCodes (halfFractionCodes p))) _)
    have hi := (NatLETA_natEncode_iff.{u} _ (diagonalModulusCodes outer p)).mpr
      (Nat.le_max_right _ (outer (halfFractionCodes p)))
    intro m n hmem hn hNm hNn a b hA hB
    obtain ⟨x, ⟨hx, vx⟩, _⟩ := cauchyRealSequenceValue_exists_unique hm.1 hmem
    obtain ⟨y, ⟨hy, vy⟩, _⟩ := cauchyRealSequenceValue_exists_unique hm.1 hn
    obtain ⟨haQ, hxa⟩ := diagonal_tail em ha _ hq hmem (tail_index_trans hw hNm)
      (x := ⟨x, hx⟩) vx hA
    obtain ⟨hbQ, hyb⟩ := diagonal_tail em ha _ hq hn (tail_index_trans hw hNn)
      (x := ⟨y, hy⟩) vy hB
    have hxy := hm.2.2 _ _ hh (ho _ hh) m n hmem hn
      (tail_index_trans hi hNm) (tail_index_trans hi hNn) ⟨x, hx⟩ ⟨y, hy⟩ vx vy
    have total := withinClassDistance_triangle em
      (withinClassDistance_triangle em (withinClassDistance_symm em hxa) hxy) hyb
    have hhalf := halfPrecision_double he hh (halfFractionCodes_spec p)
    have hquarter := halfPrecision_double hh hq (halfFractionCodes_spec _)
    rw [CauchyQuotient.add_comm _ (rationalEmbedding _ (ratClassOfCodes_mem (halfFractionCodes p))),
      CauchyQuotient.add_assoc,
      rationalEmbedding_add (ratClassOfCodes_mem _) (ratClassOfCodes_mem _)
        (ratClassOfCodes_mem _) hquarter,
      rationalEmbedding_add (ratClassOfCodes_mem _) (ratClassOfCodes_mem _)
        (ratClassOfCodes_mem _) hhalf] at total
    exact withinDistance_of_embedding_abs_sub_lt em haQ hbQ (ratClassOfCodes_mem p) total

/-- La coincidencia es de clases. No se compara el valor de los dos selectores. -/
theorem diagonal_same_limit (em : ∀ p : Prop, p ∨ ¬p)
    {s : ZFSet.{u}} {approx : Nat → FractionCodes → FractionCodes}
    (ha : Approximates approx s) (hs : IsCauchyInQuotient s)
    (hc : diagonalSequence.{u} approx ∈ cauchySequences) :
    CauchyQuotient.ofSequence ⟨diagonalSequence approx, hc⟩ = diagCClass em hs := by
  apply diagCClass_unique em hs
  let q : RationalCauchySequence.{u} := ⟨diagonalSequence approx, hc⟩
  have hrep := ((convergesInQuotient_iff_rational em).mp
    (embeddedRationalSequence_converges em q)).2
  apply (convergesInQuotient_iff_rational em).mpr
  refine ⟨hs.1, ?_⟩
  intro e he hp
  obtain ⟨d, hd, hpos, hdouble⟩ := positive_half he hp
  obtain ⟨p, rfl⟩ := exists_fractionCodes_of_mem hd
  obtain ⟨K, hK, htail⟩ := hrep _ hd hpos
  obtain ⟨N, hN, hw, hk⟩ := common_upper_index
    (natEncode_mem_omegaTA (firstWidthIndex p)) hK
  refine ⟨N, hN, ?_⟩
  intro n hn hNn x hx
  obtain ⟨r, ⟨hr, hv⟩, _⟩ := sequenceValue_exists_unique (diagonalSequence_mem approx) hn
  obtain ⟨_, hxr⟩ := diagonal_tail em ha p (mem_positiveRationals_iff.mpr ⟨hd,hpos⟩)
    hn (tail_index_trans hw hNn) hx hv
  have hrl := htail n hn (tail_index_trans hk hNn) (rationalEmbedding r hr)
    ((embeddedRationalSequence_value_iff hn).mpr ⟨r, hr, hv, rfl⟩)
  have total := withinClassDistance_triangle em hxr hrl
  rwa [rationalEmbedding_add hd hd he hdouble] at total

theorem effective_limit (em : ∀ p : Prop, p ∨ ¬p)
    {s mu : ZFSet.{u}} {approx : Nat → FractionCodes → FractionCodes}
    {outer : FractionCodes → Nat} (ha : Approximates approx s) (hm : OuterModulus s mu)
    (ho : EvaluatesModulus outer mu) :
    ∃ hc : diagonalSequence.{u} approx ∈ cauchySequences,
      CauchyQuotient.ofSequence ⟨diagonalSequence approx, hc⟩ =
        diagCClass em (outer_cauchy em hm) := by
  have hc := TA_DEF_00111_mem_cauchySequences_iff.mpr
    (cauchy_of_modulus (diagonalModulus_correct em ha hm ho))
  exact ⟨hc, diagonal_same_limit em ha (outer_cauchy em hm) hc⟩

end TratadoAnalisis.Cauchy.Chapter10EffectiveDiagonal
