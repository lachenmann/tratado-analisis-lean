import TratadoAnalisis.Cauchy.OrderedCompletion

/-! Densidad de la copia racional (§10.6).
El punto medio y una tolerancia racional menor que la semianchura permiten
traducir la aproximación absoluta en las dos desigualdades estrictas. -/
namespace TratadoAnalisis.Cauchy
universe u
open Rationals.Construction

theorem rationalEmbedding_dense (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} (hxy : x.lt y) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      x.lt (rationalEmbedding q hq) ∧ (rationalEmbedding q hq).lt y := by
  have shift : ∀ {a b : CauchyQuotient.{u}}, a.lt b → ∀ c : CauchyQuotient.{u},
      (a.add c).lt (b.add c) := by
    intro a b h c
    refine ⟨CauchyQuotient.add_le_add_right h.1 c, ?_⟩
    intro heq
    apply h.2
    have hh := congrArg (fun t : CauchyQuotient.{u} => t.add c.neg) heq
    simpa only [CauchyQuotient.add_assoc, CauchyQuotient.add_neg, CauchyQuotient.add_zero] using hh
  let m : CauchyQuotient.{u} := cauchyMidpoint x y
  let e : CauchyQuotient.{u} := (y - x) * half
  have hgap : (0 : CauchyQuotient.{u}) < y - x := by
    have h := shift hxy x.neg
    change CauchyQuotient.zero.lt (y.sub x)
    simpa only [CauchyQuotient.add_neg, CauchyQuotient.sub] using h
  have he : (0 : CauchyQuotient.{u}) < e := by
    have h := CauchyQuotient.mul_lt_mul_positive_right em hgap (half_positive em)
    change (CauchyQuotient.zero.mul half).lt e at h
    rw [CauchyQuotient.zero_mul] at h
    exact h
  obtain ⟨d, hd, h0d, _, hde⟩ := rational_positive_scale_below em e he
  obtain ⟨q, hq, r, hr, hrd⟩ := rational_approximation_exists em m d hd h0d
  let Q : CauchyQuotient.{u} := rationalEmbedding q hq
  have hre : r.lt e := by
    change r < e
    exact _root_.lt_trans (show r < rationalEmbedding d hd from hrd) hde
  have hp : m - Q < e := _root_.lt_of_le_of_lt hr.2.1 hre
  have hn : -(m - Q) < e := _root_.lt_of_le_of_lt hr.2.2 hre
  have hmx : m - x = e := midpoint_left_width x y
  have hmy : y - m = e := midpoint_right_width x y
  have hme : m - e = x := by rw [← hmx]; ring
  have hlo := shift hp (Q-e)
  change (m-Q)+(Q-e) < e+(Q-e) at hlo
  have hloL : (m-Q)+(Q-e) = m-e := by ring
  have hloR : e+(Q-e) = Q := by ring
  rw [hloL, hloR, hme] at hlo
  have hhi := shift hn m
  change -(m-Q)+m < e+m at hhi
  have hhiL : -(m-Q) + m = Q := by ring
  have hhiR : e + m = y := by rw [← hmy]; ring
  rw [hhiL, hhiR] at hhi
  exact ⟨q, hq, hlo, hhi⟩

/-- Entre dos clases estrictamente ordenadas hay un racional incrustado. -/
def RationalEmbeddingDense : Prop :=
  ∀ x y : CauchyQuotient.{u}, x.lt y →
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      x.lt (rationalEmbedding q hq) ∧ (rationalEmbedding q hq).lt y

/-- Conclusiones del capítulo 10 sobre el cociente y la incrustación existentes. -/
theorem cauchy_chapter10_package (em : ∀ p : Prop, p ∨ ¬p) :
    CauchySequentialComplete.{u} ∧ IsCauchyOrderedCompletion.{u} ∧ RationalEmbeddingDense.{u} :=
  ⟨cauchy_sequentially_complete em, cauchy_ordered_completion em,
    fun _ _ h => rationalEmbedding_dense em h⟩

end TratadoAnalisis.Cauchy
