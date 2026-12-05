import TratadoAnalisis.Cauchy.Order
import TratadoAnalisis.Foundations.RelationalFunctions

/-!
# Copia canónica de los racionales en Cauchy (§9.9)

La aplicación toma la clase de una sucesión constante. El grafo, la
aritmética y el orden se expresan con los objetos conjuntistas del tratado.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.Recursion
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.Field Rationals.Signs Rationals.OrderDefinition Rationals.TotalOrder
open Rationals.Trichotomy Rationals.NoSupremumSqrtTwo Rationals.DifferenceOrder
open Rationals.AbsoluteValue
open SequenceOperations RationalConvergence RationalDistance
open Foundations.RelationalFunctions

/-- Clase de la sucesión constante de un racional del tratado (§9.9.1). -/
def rationalEmbedding (q : ZFSet.{u}) (hq : q ∈ rationalsTA) : CauchyQuotient.{u} :=
  CauchyQuotient.ofSequence (RationalCauchySequence.constant q hq)

/-- Igualdad de imágenes e inyectividad (§9.9.2). -/
theorem rationalEmbedding_eq_iff {q r : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    rationalEmbedding q hq = rationalEmbedding r hr ↔ q = r := by
  constructor
  · intro h
    change CauchyQuotient.ofSequence (RationalCauchySequence.constant q hq) =
      CauchyQuotient.ofSequence (RationalCauchySequence.constant r hr) at h
    have hconv := CauchyQuotient.ofSequence_eq_iff.mp h
    change RationalConverges (seqSub (constantSequence q) (constantSequence r)) ratZero at hconv
    obtain ⟨d, hdQ, hd⟩ := ratSub_exists hq hr
    rw [constant_sub hq hr hdQ hd] at hconv
    have hd0 := TA_THM_00058_rational_limit_unique (TA_PRO_00112_constant_converges hdQ) hconv
    exact (ratSub_zero_iff hq hr hd).mp hd0
  · intro h
    subst r
    rfl

/-- Grafo conjuntista de la aplicación canónica, formado por separación. -/
def rationalEmbeddingGraph : ZFSet.{u} :=
  relationGraph rationalsTA cauchyQuotientTA
    (fun q C => ∃ hq : q ∈ rationalsTA, C = (rationalEmbedding q hq).val)

theorem mem_rationalEmbeddingGraph_iff {q C : ZFSet.{u}} :
    ZFSet.pair q C ∈ rationalEmbeddingGraph ↔
      ∃ hq : q ∈ rationalsTA, C = (rationalEmbedding q hq).val := by
  constructor
  · intro h
    exact (mem_relationGraph_iff.mp h).2.2
  · rintro ⟨hq, rfl⟩
    exact mem_relationGraph_iff.mpr ⟨hq, (rationalEmbedding q hq).property, hq, rfl⟩

theorem rationalEmbeddingGraph_isFunc :
    IsFuncFoundational rationalsTA cauchyQuotientTA (rationalEmbeddingGraph : ZFSet.{u}) := by
  apply relationGraph_isFunc
  intro q hq
  refine ⟨(rationalEmbedding q hq).val, ⟨(rationalEmbedding q hq).property, hq, rfl⟩, ?_⟩
  intro C hC
  obtain ⟨hq', h⟩ := hC.2
  exact h

theorem rationalEmbeddingGraph_value (q : ZFSet.{u}) (hq : q ∈ rationalsTA) :
    ZFSet.pair q (rationalEmbedding q hq).val ∈ rationalEmbeddingGraph :=
  mem_rationalEmbeddingGraph_iff.mpr ⟨hq, rfl⟩

theorem rationalEmbedding_zero :
    rationalEmbedding (ratZero : ZFSet.{u}) ratZero_mem_rationalsTA = CauchyQuotient.zero := rfl

theorem rationalEmbedding_one :
    rationalEmbedding (ratOne : ZFSet.{u}) ratOne_mem_rationalsTA = CauchyQuotient.one := rfl

theorem rationalEmbedding_add {q r s : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA)
    (h : RatAdd q r s) :
    (rationalEmbedding q hq).add (rationalEmbedding r hr) = rationalEmbedding s hs := by
  rw [rationalEmbedding, rationalEmbedding, CauchyQuotient.add_ofSequence]
  apply congrArg CauchyQuotient.ofSequence
  apply Subtype.ext
  exact constant_add hq hr hs h

theorem rationalEmbedding_mul {q r s : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA)
    (h : RatMul q r s) :
    (rationalEmbedding q hq).mul (rationalEmbedding r hr) = rationalEmbedding s hs := by
  rw [rationalEmbedding, rationalEmbedding, CauchyQuotient.mul_ofSequence]
  apply congrArg CauchyQuotient.ofSequence
  apply Subtype.ext
  exact constant_mul hq hr hs h

theorem rationalEmbedding_neg {q r : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (h : RatNeg q r) :
    (rationalEmbedding q hq).neg = rationalEmbedding r hr := by
  rw [rationalEmbedding, CauchyQuotient.neg_ofSequence]
  apply congrArg CauchyQuotient.ofSequence
  apply Subtype.ext
  exact constant_neg hq hr h

theorem rationalEmbedding_sub {q r s : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA)
    (h : RatSub q r s) :
    (rationalEmbedding q hq).sub (rationalEmbedding r hr) = rationalEmbedding s hs := by
  rw [rationalEmbedding, rationalEmbedding, CauchyQuotient.sub_ofSequence]
  apply congrArg CauchyQuotient.ofSequence
  apply Subtype.ext
  exact constant_sub hq hr hs h

theorem rationalEmbedding_ne_zero {q : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hq0 : q ≠ ratZero) :
    rationalEmbedding q hq ≠ CauchyQuotient.zero := by
  intro h
  exact hq0 ((rationalEmbedding_eq_iff hq ratZero_mem_rationalsTA).mp h)

/-- Un recíproco racional se proyecta al inverso de la clase (§9.9.4). -/
theorem rationalEmbedding_inv (em : ∀ p : Prop, p ∨ ¬p)
    {q r : ZFSet.{u}} (hq : q ∈ ratNonzeroTA) (hi : RatInv q r) :
    (CauchyQuotient.inv em (CauchyQuotient.Nonzero.ofClass
      (rationalEmbedding q (mem_ratNonzeroTA_iff.mp hq).1)
      (rationalEmbedding_ne_zero (mem_ratNonzeroTA_iff.mp hq).1 (mem_ratNonzeroTA_iff.mp hq).2))).toClass =
    rationalEmbedding r (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hi)).1 := by
  have hr := (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hi)).1
  apply CauchyQuotient.inverse_unique
    (CauchyQuotient.inverse_law em (CauchyQuotient.Nonzero.ofClass
      (rationalEmbedding q (mem_ratNonzeroTA_iff.mp hq).1)
      (rationalEmbedding_ne_zero (mem_ratNonzeroTA_iff.mp hq).1 (mem_ratNonzeroTA_iff.mp hq).2))).1
  exact (rationalEmbedding_mul (mem_ratNonzeroTA_iff.mp hq).1 hr ratOne_mem_rationalsTA
    (TA_PRO_00063_inverse_law hq hi).1).trans rationalEmbedding_one

/-! ## Orden de la copia racional -/

private theorem constant_margin_iff (q r : ZFSet.{u})
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLT q r ↔ EventualStrictMargin (RationalCauchySequence.constant q hq) (RationalCauchySequence.constant r hr) := by
  constructor
  · intro hqr
    obtain ⟨gap, hgap, hsub⟩ := ratSub_exists hr hq
    have h0gap := ratSub_positive hr hq hqr hsub
    obtain ⟨d, hd, h0d, hdouble⟩ := positive_half hgap h0gap
    have hdgap := ratLT_add_left_local ratZero_mem_rationalsTA hd hd h0d
      (ratAdd_zero_right_rel hd) hdouble
    refine ⟨d, hd, h0d, ∅, omegaTA_isInductive.1, ?_⟩
    intro n hn _ x y s hx hy hs
    have ex := (constantSequence_value_iff hq hn).mp hx
    have ey := (constantSequence_value_iff hr hn).mp hy
    subst x
    subst y
    exact ratLT_add_left_local hd hgap hq hdgap hs
      (ratAdd_comm_rel hgap hq (ratSub_add_cancel hr hq hsub))
  · rintro ⟨d, hd, h0d, N, hN, ht⟩
    obtain ⟨s, hsQ, hs⟩ := ratAdd_exists hq hd
    have hqs := ratLT_add_left_local ratZero_mem_rationalsTA hd hq h0d
      (ratAdd_zero_right_rel hq) hs
    have hsr := ht N hN (natLE_refl_local hN) q r s
      ((constantSequence_value_iff hq hN).mpr rfl)
      ((constantSequence_value_iff hr hN).mpr rfl) hs
    exact ratLT_of_lt_of_le_local hq hsQ hr hqs hsr.1

/-- Preservación y reflexión del orden estricto (§9.9.5). -/
theorem rationalEmbedding_lt_iff (em : ∀ p : Prop, p ∨ ¬p) (q r : ZFSet.{u})
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLT q r ↔ (rationalEmbedding q hq).lt (rationalEmbedding r hr) :=
  (constant_margin_iff q r hq hr).trans
    (CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin em).symm

/-- Preservación y reflexión del orden no estricto, mediante comparación asintótica. -/
theorem rationalEmbedding_le_iff (q r : ZFSet.{u})
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLE q r ↔ (rationalEmbedding q hq).le (rationalEmbedding r hr) := by
  constructor
  · intro hqr
    apply CauchyQuotient.ofSequence_le_iff.mpr
    intro e he h0e
    refine ⟨∅, omegaTA_isInductive.1, ?_⟩
    intro n hn _ x y s hx hy hs
    have ex := (constantSequence_value_iff hq hn).mp hx
    have ey := (constantSequence_value_iff hr hn).mp hy
    subst x
    subst y
    have hsQ := funcFoundational_value_mem ratAddGraph_isFunc hs
    have hrs := ratLT_add_left_local ratZero_mem_rationalsTA he hr h0e
      (ratAdd_zero_right_rel hr) hs
    exact ratLE_lt_trans hq hr hsQ hqr hrs
  · intro h
    have ha := CauchyQuotient.ofSequence_le_iff.mp h
    rcases TA_PRO_00172_rational_trichotomy hq hr with hlt | heq | hgt
    · exact hlt.1
    · subst r
      exact ratLE_refl hq
    · obtain ⟨d, hd, hsub⟩ := ratSub_exists hq hr
      have h0d := ratSub_positive hq hr hgt hsub
      obtain ⟨N, hN, ht⟩ := ha d hd h0d
      have hsum := ratAdd_comm_rel hd hr (ratSub_add_cancel hq hr hsub)
      have hbad := ht N hN (natLE_refl_local hN) q r q
        ((constantSequence_value_iff hq hN).mpr rfl)
        ((constantSequence_value_iff hr hN).mpr rfl) hsum
      exact (hbad.2 rfl).elim

end TratadoAnalisis.Cauchy
