import TratadoAnalisis.Comparison.Positive
import TratadoAnalisis.Comparison.Addition

/-! §11.4.5. El producto signado por casos en los factores del cociente. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Naturals.Recursion Foundations.FunctionSpace
open Dedekind.Definition Dedekind.Multiplication Dedekind.Positivity Dedekind.Signs
open Dedekind.Chapter06Multiplicative

private theorem sign_cases (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    x = 0 ∨ 0 < x ∨ 0 < -x := by
  rcases em (x = 0) with h | h
  · exact Or.inl h
  rcases CauchyQuotient.le_total em 0 x with hx | hx
  · exact Or.inr (Or.inl ⟨hx, Ne.symm h⟩)
  have hs : x + -x ≤ 0 + -x := CauchyQuotient.add_le_add_right hx (-x)
  rw [add_neg_cancel, zero_add] at hs
  refine Or.inr (Or.inr ⟨hs, ?_⟩)
  intro he
  have e : (0 : CauchyQuotient.{u}) = -x := he
  exact h (neg_eq_zero.mp e.symm)

private theorem negative_trace (em : ∀ p : Prop, p ∨ ¬p)
    {x : CauchyQuotient.{u}} (hx : 0 < -x) : IsNegativeCut (phi x) := by
  apply (TA_LEM_00024_negative_iff_positive_neg em (phi_mem em x)).mpr
  rw [← phi_neg em]
  exact phi_positive_cut em hx

theorem phi_mul (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    phi (x * y) = dedMul (phi x) (phi y) := by
  unfold dedMul
  rcases sign_cases em x with rfl | hx
  · rw [zero_mul, phi_zero em, TA_DEF_00096_zero_left]
  rcases sign_cases em y with rfl | hy
  · rw [mul_zero, phi_zero em, TA_DEF_00096_zero_right]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [TA_DEF_00096_of_pos_pos (phi_positive_cut em hx) (phi_positive_cut em hy)]
    exact (phi_positiveMul em hx hy).2.2
  · rw [TA_DEF_00096_of_pos_neg (phi_positive_cut em hx) (negative_trace em hy),
      ← phi_neg em y, ← (phi_positiveMul em hx hy).2.2, ← phi_neg em, mul_neg, neg_neg]
  · rw [TA_DEF_00096_of_neg_pos (negative_trace em hx) (phi_positive_cut em hy),
      ← phi_neg em x, ← (phi_positiveMul em hx hy).2.2, ← phi_neg em, neg_mul, neg_neg]
  · rw [TA_DEF_00096_of_neg_neg (negative_trace em hx) (negative_trace em hy),
      ← phi_neg em x, ← phi_neg em y, ← (phi_positiveMul em hx hy).2.2, neg_mul_neg]

theorem phi_mul_value (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedMulFunction (ZFSet.pair (phi x) (phi y)) (phi (x * y)) :=
  dedMul_value_iff.mpr ⟨phi_mem em x, phi_mem em y, phi_mem em _, phi_mul em x y⟩

end TratadoAnalisis.Comparison
