import TratadoAnalisis.Comparison.Trace
import TratadoAnalisis.Dedekind.Chapter06Multiplicative

/-! §11.4.4. Producto de dos trazas positivas, antes de comparar el orden de
las dos completaciones. La densidad se usa dos veces en la inclusión inversa. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Naturals.Recursion
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.TotalOrder Rationals.Trichotomy
open Dedekind.Positivity Dedekind.PositiveMultiplication Dedekind.Chapter06Multiplicative
open Foundations.FunctionSpace

theorem phi_positive_cut (em : ∀ p : Prop, p ∨ ¬p)
    {x : CauchyQuotient.{u}} (hx : 0 < x) : IsPositiveCut (phi x) := by
  apply TA_LEM_00023_zero_mem_implies_positive (phi_mem em x)
  apply (mem_phi_iff x ratZero_mem_rationalsTA).mpr
  rw [rationalEmbedding_zero]
  exact hx

private theorem positive_embedding_iff (em : ∀ p : Prop, p ∨ ¬p)
    {p : ZFSet.{u}} (hp : p ∈ rationalsTA) :
    RatLT ratZero p ↔ 0 < rationalEmbedding p hp := by
  have h := rationalEmbedding_lt_iff em ratZero p ratZero_mem_rationalsTA hp
  rw [rationalEmbedding_zero] at h
  exact h

private theorem positive_product (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have h : 0 * y < x * y := CauchyQuotient.mul_lt_mul_positive_right em hx hy
  rw [zero_mul] at h
  exact h

/-- Un paso de densidad entre z/y y x, con la desigualdad transportada
de vuelta por multiplicación por y. -/
private theorem lower_factor (em : ∀ p : Prop, p ∨ ¬p)
    {x y z : CauchyQuotient.{u}} (hy : 0 < y) (hz : 0 < z) (h : z < x * y) :
    ∃ (p : ZFSet.{u}) (hp : p ∈ rationalsTA),
      0 < rationalEmbedding p hp ∧ rationalEmbedding p hp < x ∧ z < rationalEmbedding p hp * y := by
  let Y := CauchyQuotient.Nonzero.ofClass y (Ne.symm hy.2)
  let i := (CauchyQuotient.inv em Y).toClass
  have hi : 0 < i := CauchyQuotient.inverse_positive em hy
  have hyi : y * i = 1 := (CauchyQuotient.inverse_law em Y).1
  have hiy : i * y = 1 := (CauchyQuotient.inverse_law em Y).2
  have hlt : z * i < x * y * i := CauchyQuotient.mul_lt_mul_positive_right em h hi
  rw [mul_assoc, hyi, mul_one] at hlt
  obtain ⟨p, hp, h₁, h₂⟩ := trace_between em hlt
  have h₃ : z * i * y < rationalEmbedding p hp * y :=
    CauchyQuotient.mul_lt_mul_positive_right em h₁ hy
  rw [mul_assoc, hiy, mul_one] at h₃
  exact ⟨p, hp, lt_trans (positive_product em hz hi) h₁, h₂, h₃⟩

/-- Dos racionales positivos por debajo de los factores cuyo producto supera z. -/
private theorem lower_factors (em : ∀ p : Prop, p ∨ ¬p)
    {x y z : CauchyQuotient.{u}} (hx : 0 < x) (hy : 0 < y) (h : z < x * y)
    (hsign : z ≤ 0 ∨ 0 < z) :
    ∃ (p q : ZFSet.{u}) (hp : p ∈ rationalsTA) (hq : q ∈ rationalsTA),
      0 < rationalEmbedding p hp ∧ rationalEmbedding p hp < x ∧
      0 < rationalEmbedding q hq ∧ rationalEmbedding q hq < y ∧
      z < rationalEmbedding p hp * rationalEmbedding q hq := by
  rcases hsign with hnonpos | hpos
  · obtain ⟨p, hp, h0p, hpx⟩ := trace_between em hx
    obtain ⟨q, hq, h0q, hqy⟩ := trace_between em hy
    exact ⟨p, q, hp, hq, h0p, hpx, h0q, hqy, lt_of_le_of_lt hnonpos (positive_product em h0p h0q)⟩
  · obtain ⟨p, hp, h0p, hpx, hzp⟩ := lower_factor em hy hpos h
    rw [mul_comm] at hzp
    obtain ⟨q, hq, h0q, hqy, hzq⟩ := lower_factor em h0p hpos hzp
    rw [mul_comm] at hzq
    exact ⟨p, q, hp, hq, h0p, hpx, h0q, hqy, hzq⟩

theorem phi_mul_subset_positiveMul (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hx : 0 < x) (hy : 0 < y) :
    phi (x * y) ⊆ dedPositiveMul (phi x) (phi y) := by
  intro r hr
  have hrQ := phi_subset _ hr
  have hsign : rationalEmbedding r hrQ ≤ 0 ∨ 0 < rationalEmbedding r hrQ := by
    rcases TA_PRO_00172_rational_trichotomy hrQ ratZero_mem_rationalsTA with h | h | h
    · have hlt := (rationalEmbedding_lt_iff em _ _ hrQ ratZero_mem_rationalsTA).mp h
      rw [rationalEmbedding_zero] at hlt
      exact Or.inl hlt.1
    · subst r
      exact Or.inl (le_of_eq rationalEmbedding_zero)
    · exact Or.inr ((positive_embedding_iff em hrQ).mp h)
  obtain ⟨p, q, hp, hq, h0p, hpx, h0q, hqy, hlt⟩ :=
    lower_factors em hx hy ((mem_phi_iff _ hrQ).mp hr) hsign
  obtain ⟨pq, hpq, hm⟩ := ratMul_exists hp hq
  have hmul : rationalEmbedding p hp * rationalEmbedding q hq = rationalEmbedding pq hpq :=
    rationalEmbedding_mul hp hq hpq hm
  rw [hmul] at hlt
  exact mem_positiveMul_of_witness hrQ ((mem_phi_iff x hp).mpr hpx)
    ((positive_embedding_iff em hp).mpr h0p) ((mem_phi_iff y hq).mpr hqy)
    ((positive_embedding_iff em hq).mpr h0q) hm ((rationalEmbedding_lt_iff em _ _ hrQ hpq).mpr hlt)

theorem positiveMul_subset_phi_mul (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hx : 0 < x) :
    dedPositiveMul (phi x) (phi y) ⊆ phi (x * y) := by
  intro r hr
  obtain ⟨hrQ, p, hp, q, hq, pq, hm, hlt⟩ := TA_DEF_00093_mem_positiveMul_iff.mp hr
  obtain ⟨hpx, _⟩ := TA_DEF_00092_mem_positivePart_iff.mp hp
  obtain ⟨hqy, h0q⟩ := TA_DEF_00092_mem_positivePart_iff.mp hq
  have hpQ := phi_subset x hpx
  have hqQ := phi_subset y hqy
  have hpq := funcFoundational_value_mem ratMulGraph_isFunc hm
  have h₁ : rationalEmbedding r hrQ < rationalEmbedding pq hpq :=
    (rationalEmbedding_lt_iff em _ _ hrQ hpq).mp hlt
  have hmul : rationalEmbedding p hpQ * rationalEmbedding q hqQ = rationalEmbedding pq hpq :=
    rationalEmbedding_mul hpQ hqQ hpq hm
  rw [← hmul] at h₁
  have h₂ : rationalEmbedding p hpQ * rationalEmbedding q hqQ < x * rationalEmbedding q hqQ :=
    CauchyQuotient.mul_lt_mul_positive_right em ((mem_phi_iff x hpQ).mp hpx)
      ((positive_embedding_iff em hqQ).mp h0q)
  have h₃ : rationalEmbedding q hqQ * x < y * x :=
    CauchyQuotient.mul_lt_mul_positive_right em ((mem_phi_iff y hqQ).mp hqy) hx
  rw [mul_comm _ x, mul_comm y x] at h₃
  exact (mem_phi_iff _ hrQ).mpr (lt_trans h₁ (lt_trans h₂ h₃))

theorem phi_positiveMul (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hx : 0 < x) (hy : 0 < y) :
    phi x ∈ positiveCutsTA ∧ phi y ∈ positiveCutsTA ∧
      phi (x * y) = dedPositiveMul (phi x) (phi y) := by
  refine ⟨TA_DEF_00091_mem_positiveCuts_iff.mpr (phi_positive_cut em hx),
    TA_DEF_00091_mem_positiveCuts_iff.mpr (phi_positive_cut em hy), ?_⟩
  exact ZFSet.ext (fun _ => ⟨fun h => phi_mul_subset_positiveMul em hx hy h,
    fun h => positiveMul_subset_phi_mul em hx h⟩)

theorem phi_positiveMul_value (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hx : 0 < x) (hy : 0 < y) :
    FunctionValue (cartesianProductFoundational positiveCutsTA positiveCutsTA)
      positiveCutsTA positiveMulFunction (ZFSet.pair (phi x) (phi y)) (phi (x * y)) := by
  obtain ⟨h₁, h₂, he⟩ := phi_positiveMul em hx hy
  exact positiveMul_value_iff.mpr ⟨h₁, h₂,
    TA_DEF_00091_mem_positiveCuts_iff.mpr (phi_positive_cut em (positive_product em hx hy)), he⟩

end TratadoAnalisis.Comparison
