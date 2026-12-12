import TratadoAnalisis.Comparison.Trace
import TratadoAnalisis.Dedekind.Chapter06Additive

/-! §§11.4.2–3. La densidad se aplica en el cociente antes de usar el orden de Φ. -/
namespace TratadoAnalisis.Comparison

universe u

open Cauchy Dedekind.Addition Dedekind.Negation Dedekind.AdditiveGroup Dedekind.Definition
open Rationals.Additive Rationals.Signs

private theorem shift {x y : CauchyQuotient.{u}} (h : x < y) (z : CauchyQuotient.{u}) :
    x + z < y + z := by
  refine ⟨CauchyQuotient.add_le_add_right h.1 z, ?_⟩
  intro eq
  change x.add z = y.add z at eq
  have t := congrArg (fun a : CauchyQuotient.{u} => a.add z.neg) eq
  exact h.2 (by simpa only [CauchyQuotient.add_assoc, CauchyQuotient.add_neg,
    CauchyQuotient.add_zero] using t)

theorem phi_add (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    phi (x + y) = dedAdd (phi x) (phi y) := by
  apply ZFSet.ext
  intro r
  rw [TA_DEF_00085_mem_dedAdd_iff]
  constructor
  · intro hr
    have h := phi_subset _ hr
    have hlt : rationalEmbedding r h < x + y := (mem_phi_iff _ h).mp hr
    have hgap := shift hlt (-y)
    rw [add_assoc, add_neg_cancel, add_zero] at hgap
    obtain ⟨p, hp, hl, hu⟩ := trace_between em hgap
    obtain ⟨q, hq, hs⟩ := ratSub_exists h hp
    have eq : rationalEmbedding r h - rationalEmbedding p hp = rationalEmbedding q hq :=
      rationalEmbedding_sub h hp hq hs
    have hqy : rationalEmbedding q hq < y := by
      have step := shift hl (y - rationalEmbedding p hp)
      have el : rationalEmbedding r h + -y + (y - rationalEmbedding p hp) =
          rationalEmbedding r h - rationalEmbedding p hp := by ring
      have er : rationalEmbedding p hp + (y - rationalEmbedding p hp) = y := by ring
      rwa [el, er, eq] at step
    exact ⟨h, p, (mem_phi_iff x hp).mpr hu, q, (mem_phi_iff y hq).mpr hqy,
      ratAdd_comm_rel hq hp (ratSub_add_cancel h hp hs)⟩
  · rintro ⟨h, p, hp, q, hq, hs⟩
    have hpQ := phi_subset x hp
    have hqQ := phi_subset y hq
    apply (mem_phi_iff _ h).mpr
    rw [← rationalEmbedding_add hpQ hqQ h hs]
    have left := shift (show rationalEmbedding p hpQ < x from (mem_phi_iff _ hpQ).mp hp)
      (rationalEmbedding q hqQ)
    have right := shift (show rationalEmbedding q hqQ < y from (mem_phi_iff _ hqQ).mp hq) x
    rw [add_comm _ x, add_comm y x] at right
    exact lt_trans left right

theorem phi_zero (em : ∀ p : Prop, p ∨ ¬p) :
    phi (0 : CauchyQuotient.{u}) = dedZero := by
  apply ZFSet.ext
  intro q
  rw [dedZero, TA_DEF_00081_mem_rationalSection_iff]
  constructor
  · intro h
    have hq := phi_subset _ h
    exact ⟨hq, (rationalEmbedding_lt_iff em _ _ hq ratZero_mem_rationalsTA).mpr
      ((mem_phi_iff _ hq).mp h)⟩
  · rintro ⟨hq, h⟩
    exact (mem_phi_iff _ hq).mpr
      ((rationalEmbedding_lt_iff em _ _ hq ratZero_mem_rationalsTA).mp h)

theorem phi_neg (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    phi (-x) = dedNeg (phi x) := by
  have hx := phi_mem em x
  apply TA_PRO_00089_dedAdd_cancel_left em (phi_mem em _) (TA_PRO_00087_dedNeg_mem em hx) hx
  rw [← phi_add em, add_neg_cancel, phi_zero em, (TA_COR_00020_dedAdd_neg_bilateral em hx).1]

end TratadoAnalisis.Comparison
