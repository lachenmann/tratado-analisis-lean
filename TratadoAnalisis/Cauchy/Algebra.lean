import TratadoAnalisis.Cauchy.SequentialCompleteness
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-! Algebraic notation for the existing set quotient; no new carrier or completion. -/
namespace TratadoAnalisis.Cauchy.CauchyQuotient
universe u
instance (priority := 2000) : Zero CauchyQuotient.{u} := ⟨zero⟩
instance (priority := 2000) : One CauchyQuotient.{u} := ⟨one⟩
instance (priority := 2000) : Add CauchyQuotient.{u} := ⟨add⟩
instance (priority := 2000) : Mul CauchyQuotient.{u} := ⟨mul⟩
instance (priority := 2000) : Neg CauchyQuotient.{u} := ⟨neg⟩
instance (priority := 2000) : CommRing CauchyQuotient.{u} :=
  CommRing.ofMinimalAxioms add_assoc zero_add neg_add mul_assoc mul_comm one_mul mul_add
instance (priority := 2000) : LE CauchyQuotient.{u} := ⟨le⟩
instance (priority := 2000) : LT CauchyQuotient.{u} := ⟨lt⟩
instance (priority := 2000) cauchyPartialOrder : PartialOrder CauchyQuotient.{u} where
  le := le
  lt := lt
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨h, fun hr => hn (le_antisymm h hr)⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, fun he => hn (he ▸ le_refl x)⟩
instance (priority := 2000) cauchyPreorder : Preorder CauchyQuotient.{u} := cauchyPartialOrder.toPreorder
instance (priority := 2000) : IsOrderedAddMonoid CauchyQuotient.{u} where
  add_le_add_left a b h c := by
    exact add_le_add_right h c
instance (priority := 2000) : ZeroLEOneClass CauchyQuotient.{u} where
  zero_le_one := by
    change zero.le one
    have h := (rationalEmbedding_le_iff _ _ Rationals.Additive.ratZero_mem_rationalsTA
      Rationals.Multiplicative.ratOne_mem_rationalsTA).mp Rationals.StrictOrder.ratZero_lt_one.1
    simpa only [rationalEmbedding_zero, rationalEmbedding_one] using h
instance (priority := 2000) : IsOrderedRing CauchyQuotient.{u} :=
  IsOrderedRing.of_mul_nonneg (fun _ _ => mul_nonneg)
instance (priority := 2000) : Nontrivial CauchyQuotient.{u} := ⟨⟨zero, one, zero_ne_one⟩⟩

abbrev noZeroDivisors (em : ∀ p : Prop, p ∨ ¬p) : NoZeroDivisors CauchyQuotient.{u} where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    rcases em (x = 0) with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, _, hi, _⟩ := (inverse_exists_unique em hx).exists
      right
      have hh := congrArg (fun z : CauchyQuotient.{u} => i * z) h
      change x * i = 1 at hi
      have hix : i * x = 1 := by simpa only [_root_.mul_comm i x] using hi
      rw [← _root_.mul_assoc, hix, _root_.one_mul] at hh
      exact hh.trans (mul_zero i)

/-- Strict multiplication proved by cancellation with the existing local inverse. -/
theorem mul_lt_mul_positive_right (em : ∀ p : Prop, p ∨ ¬p)
    {x y z : CauchyQuotient.{u}} (hxy : x.lt y) (hz : zero.lt z) :
    (x.mul z).lt (y.mul z) := by
  refine ⟨?_, ?_⟩
  · change x * z ≤ y * z
    exact _root_.mul_le_mul_of_nonneg_right hxy.1 hz.1
  · intro h
    obtain ⟨i, _, hi, _⟩ := (inverse_exists_unique em (Ne.symm hz.2)).exists
    have hh := congrArg (fun t : CauchyQuotient.{u} => t.mul i) h
    exact hxy.2 (by simpa only [mul_assoc, hi, mul_one] using hh)

instance (priority := 2000) : IsOrderedCancelAddMonoid CauchyQuotient.{u} where
  add_le_add_left _ _ h c := add_le_add_right h c
  le_of_add_le_add_left a b c h := by
    have hh := add_le_add_right h a.neg
    have e1 : (a.add b).add a.neg = b := by
      rw [add_comm a b, add_assoc, add_neg, add_zero]
    have e2 : (a.add c).add a.neg = c := by
      rw [add_comm a c, add_assoc, add_neg, add_zero]
    exact e1 ▸ e2 ▸ hh

abbrev strictOrderedRing (em : ∀ p : Prop, p ∨ ¬p) : IsStrictOrderedRing CauchyQuotient.{u} where
  mul_lt_mul_of_pos_left a ha b c hbc := by
    change (a.mul b).lt (a.mul c)
    have h := mul_lt_mul_positive_right em hbc ha
    simpa only [mul_comm b a, mul_comm c a] using h
  mul_lt_mul_of_pos_right _ hc _ _ hab := mul_lt_mul_positive_right em hab hc

end TratadoAnalisis.Cauchy.CauchyQuotient
