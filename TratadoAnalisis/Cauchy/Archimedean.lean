import TratadoAnalisis.Cauchy.Algebra

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Integers.Order Rationals.NatEmbedding
open Rationals.OrderDefinition Rationals.Construction Rationals.Additive Rationals.TotalOrder Rationals.Multiplicative
open Rationals.Archimedean Rationals.Field Rationals.InverseOrder

namespace CauchyQuotient

def natNumeral : Nat → CauchyQuotient.{u}
  | 0 => zero
  | n + 1 => (natNumeral n).add one

end CauchyQuotient

theorem rationalEmbedding_natNumeral (n : Nat) :
    rationalEmbedding (natRational (natEncode n : ZFSet.{u}))
      (natRational_mem (natEncode_mem_omegaTA n)) = CauchyQuotient.natNumeral n := by
  induction n with
  | zero => exact rationalEmbedding_zero
  | succ n ih =>
    have h := rationalEmbedding_add (natRational_mem (natEncode_mem_omegaTA n))
      ratOne_mem_rationalsTA (natRational_mem (natEncode_mem_omegaTA (n + 1)))
      (natRational_add_nat n 1)
    simpa only [CauchyQuotient.natNumeral, ← ih, rationalEmbedding_one] using h.symm

end TratadoAnalisis.Cauchy

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Integers.Order Rationals.NatEmbedding
open Rationals.OrderDefinition Rationals.Construction Rationals.Additive Rationals.TotalOrder Rationals.Multiplicative
open Rationals.Archimedean Rationals.Field Rationals.InverseOrder Rationals.StrictOrder

namespace CauchyQuotient

theorem numeral_eq_natCast (n : Nat) : natNumeral.{u} n = (n : CauchyQuotient.{u}) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (natNumeral n) + 1 = ((n + 1 : Nat) : CauchyQuotient.{u})
    rw [ih, Nat.cast_add, Nat.cast_one]

theorem inverse_positive (em : ∀ p : Prop, p ∨ ¬p)
    {x : CauchyQuotient.{u}} (hx : zero.lt x) :
    zero.lt (inv em (Nonzero.ofClass x (Ne.symm hx.2))).toClass := by
  let i := inv em (Nonzero.ofClass x (Ne.symm hx.2))
  have hi : x * i.toClass = 1 := (inverse_law em (Nonzero.ofClass x (Ne.symm hx.2))).1
  have hne := i.toClass_ne_zero
  rcases le_total em zero i.toClass with h0i | hi0
  · exact ⟨h0i, Ne.symm hne⟩
  · have hbad : (1 : CauchyQuotient.{u}) ≤ 0 := by
      simpa only [hi] using (_root_.mul_nonpos_of_nonneg_of_nonpos (a := x) (b := i.toClass) hx.1 hi0)
    exact ((_root_.zero_lt_one : (0 : CauchyQuotient.{u}) < 1).not_ge hbad).elim

end CauchyQuotient

theorem cauchy_archimedean (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) : ∃ n : Nat, x.lt (CauchyQuotient.natNumeral n) := by

  rcases em (CauchyQuotient.zero.lt x) with hx | hx
  · let y := (CauchyQuotient.inv em (CauchyQuotient.Nonzero.ofClass x (Ne.symm hx.2))).toClass
    have hy : CauchyQuotient.zero.lt y := CauchyQuotient.inverse_positive em hx
    have hxy : x * y = 1 := (CauchyQuotient.inverse_law em
      (CauchyQuotient.Nonzero.ofClass x (Ne.symm hx.2))).1
    obtain ⟨q, hq, h0q, hQpos, hQy⟩ := rational_positive_scale_below em y hy
    have hqNZ := mem_ratNonzeroTA_iff.mpr ⟨hq, Ne.symm h0q.2⟩
    obtain ⟨iq, hiqNZ, hiq, _, _⟩ := exists_inverse_of_mem_ratNonzeroTA hqNZ
    have hiqQ := (mem_ratNonzeroTA_iff.mp hiqNZ).1
    have h0iq := ratInv_positive hq hiq h0q
    let Q := rationalEmbedding q hq
    let I := rationalEmbedding iq hiqQ
    have hIpos : (0 : CauchyQuotient.{u}) < I := by
      change CauchyQuotient.zero.lt (rationalEmbedding iq hiqQ)
      have h := (rationalEmbedding_lt_iff em ratZero iq ratZero_mem_rationalsTA hiqQ).mp h0iq
      simpa only [rationalEmbedding_zero] using h
    have hQI : Q * I = 1 := by
      have h := (CauchyQuotient.inverse_law em (CauchyQuotient.Nonzero.ofClass Q
        (rationalEmbedding_ne_zero hq (Ne.symm h0q.2)))).1
      rw [rationalEmbedding_inv em hqNZ hiq] at h
      exact h
    have hQx : Q * x < 1 := by
      have h := CauchyQuotient.mul_lt_mul_positive_right em hQy hx
      change Q * x < y * x at h
      simpa only [hxy, _root_.mul_comm y x] using h
    have hxI : x < I := by
      have h := CauchyQuotient.mul_lt_mul_positive_right em hQx hIpos
      change (Q * x) * I < 1 * I at h
      have he : (Q * x) * I = x := by
        calc
          (Q * x) * I = x * (Q * I) := by rw [_root_.mul_comm Q x, _root_.mul_assoc]
          _ = x := by rw [hQI, _root_.mul_one]
      simpa only [he, _root_.one_mul] using h
    obtain ⟨N, hN, hIN⟩ := TA_THM_00031_rational_archimedean hiqQ
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hN
    refine ⟨n, ?_⟩
    have h := (rationalEmbedding_lt_iff em iq (natRational (natEncode n)) hiqQ
      (natRational_mem (natEncode_mem_omegaTA n))).mp hIN
    rw [rationalEmbedding_natNumeral] at h
    exact _root_.lt_trans hxI h
  · have hx0 : x.le CauchyQuotient.zero := by
      rcases CauchyQuotient.le_total em x CauchyQuotient.zero with h | h
      · exact h
      · rcases em (x = CauchyQuotient.zero) with he | he
        · rw [he]; exact CauchyQuotient.le_refl _
        · exact (hx ⟨h, Ne.symm he⟩).elim
    refine ⟨1, ?_⟩
    simp only [CauchyQuotient.natNumeral, CauchyQuotient.zero_add]
    change x < (1 : CauchyQuotient.{u})
    exact _root_.lt_of_le_of_lt hx0 _root_.zero_lt_one

end TratadoAnalisis.Cauchy

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Integers.Order Rationals.NatEmbedding
open Rationals.OrderDefinition Rationals.Construction Rationals.Additive Rationals.TotalOrder Rationals.Multiplicative
open Rationals.Archimedean Rationals.Field Rationals.InverseOrder Rationals.StrictOrder

def half : CauchyQuotient.{u} := rationalEmbedding (rationalScale 1) (rationalScale_mem 1)

theorem half_positive (em : ∀ p : Prop, p ∨ ¬p) : (0 : CauchyQuotient.{u}) < half := by
  change CauchyQuotient.zero.lt (rationalEmbedding (rationalScale 1) (rationalScale_mem 1))
  have h := (rationalEmbedding_lt_iff em ratZero (rationalScale 1)
    ratZero_mem_rationalsTA (rationalScale_mem 1)).mp (rationalScale_positive 1)
  simpa only [rationalEmbedding_zero] using h

theorem two_mul_half : (2 : CauchyQuotient.{u}) * half = 1 := by
  have h := rationalEmbedding_mul (natRational_mem (natEncode_mem_omegaTA 2))
    (rationalScale_mem 1) ratOne_mem_rationalsTA
    (TA_PRO_00063_inverse_law (mem_ratNonzeroTA_iff.mpr
      ⟨natRational_mem (natEncode_mem_omegaTA 2), by
        have hpos := (TA_COR_00008_natRational_strict_order_iff
          (natEncode_mem_omegaTA 0) (natEncode_mem_omegaTA 2)).mp
          ⟨(NatLETA_natEncode_iff 0 2).mpr (by omega), by
            intro he; have hh := natEncode_injective he; omega⟩
        exact Ne.symm hpos.2⟩) (rationalScale_inverse 1)).1
  rw [rationalEmbedding_natNumeral, CauchyQuotient.numeral_eq_natCast,
    rationalEmbedding_one] at h
  exact h

theorem half_add_half : half.{u} + half = 1 := by
  calc
    half + half = (2 : CauchyQuotient.{u}) * half := by ring
    _ = 1 := two_mul_half

theorem midpoint_left_width (l r : CauchyQuotient.{u}) :
    (l + r) * half - l = (r - l) * half := by
  have h : l * (half + half) = l := by rw [half_add_half, _root_.mul_one]
  calc
    (l + r) * half - l = (l + r) * half - l * (half + half) := by rw [h]
    _ = (r - l) * half := by ring

theorem midpoint_right_width (l r : CauchyQuotient.{u}) :
    r - (l + r) * half = (r - l) * half := by
  have h : r * (half + half) = r := by rw [half_add_half, _root_.mul_one]
  calc
    r - (l + r) * half = r * (half + half) - (l + r) * half := by rw [h]
    _ = (r - l) * half := by ring

theorem natCast_le_of_le (m n : Nat) (h : m ≤ n) :
    (m : CauchyQuotient.{u}) ≤ (n : CauchyQuotient.{u}) := by
  change (m : CauchyQuotient.{u}).le (n : CauchyQuotient.{u})
  have hrat : RatLE (natRational (natEncode m : ZFSet.{u})) (natRational (natEncode n)) :=
    (TA_COR_00008_natRational_order_iff (natEncode_mem_omegaTA m)
    (natEncode_mem_omegaTA n)).mp ((NatLETA_natEncode_iff m n).mpr h)
  have hc := (rationalEmbedding_le_iff _ _ (natRational_mem (natEncode_mem_omegaTA m))
    (natRational_mem (natEncode_mem_omegaTA n))).mp hrat
  simpa only [rationalEmbedding_natNumeral, CauchyQuotient.numeral_eq_natCast] using hc

theorem nat_succ_le_two_pow (n : Nat) : ((n + 1 : Nat) : CauchyQuotient.{u}) ≤ 2 ^ n := by
  have hboth : ∀ n : Nat, ((n + 1 : Nat) : CauchyQuotient.{u}) ≤ 2 ^ n ∧
      (1 : CauchyQuotient.{u}) ≤ 2 ^ n := by
    intro n
    induction n with
    | zero =>
      constructor <;> simpa only [Nat.zero_add, Nat.cast_one, pow_zero] using
        (_root_.le_refl (1 : CauchyQuotient.{u}))
    | succ n ih =>
      have hp0 : (0 : CauchyQuotient.{u}) ≤ 2 ^ n := _root_.le_trans _root_.zero_le_one ih.2
      have he : (2 : CauchyQuotient.{u}) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      rw [he]
      constructor
      · calc
          ((n + 1 + 1 : Nat) : CauchyQuotient.{u}) = (n + 1 : Nat) + (1 : CauchyQuotient.{u}) := by simp only [Nat.cast_add, Nat.cast_one]
          _ ≤ 2 ^ n + 2 ^ n := _root_.add_le_add ih.1 ih.2
      · exact _root_.le_trans ih.2 (_root_.le_add_of_nonneg_right hp0)
  exact (hboth n).1
theorem width_eventually_lt (em : ∀ p : Prop, p ∨ ¬p)
    (w e : CauchyQuotient.{u}) (he : 0 < e) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → w * half ^ n < e := by
  letI := CauchyQuotient.strictOrderedRing.{u} em
  let i := (CauchyQuotient.inv em (CauchyQuotient.Nonzero.ofClass e (Ne.symm he.2))).toClass
  have hei : e * i = 1 := (CauchyQuotient.inverse_law em
    (CauchyQuotient.Nonzero.ofClass e (Ne.symm he.2))).1
  obtain ⟨N, hN⟩ := cauchy_archimedean em (w * i)
  rw [CauchyQuotient.numeral_eq_natCast] at hN
  refine ⟨N, ?_⟩
  intro n hNn
  have hcast : (N : CauchyQuotient.{u}) ≤ (n + 1 : Nat) := natCast_le_of_le N (n + 1) (by omega)
  have hbound := _root_.lt_of_lt_of_le hN (_root_.le_trans hcast (nat_succ_le_two_pow n))
  have hpow : (0 : CauchyQuotient.{u}) < half ^ n := pow_pos (half_positive em) n
  have hinv : (2 : CauchyQuotient.{u}) ^ n * half ^ n = 1 := by
    rw [← mul_pow, two_mul_half, one_pow]
  have hsmall : (w * i) * half ^ n < 1 := by
    simpa only [hinv] using _root_.mul_lt_mul_of_pos_right hbound hpow
  have hlast := _root_.mul_lt_mul_of_pos_right hsmall he
  have heq : ((w * i) * half ^ n) * e = w * half ^ n := by
    calc
      ((w * i) * half ^ n) * e = (w * half ^ n) * (e * i) := by ac_rfl
      _ = w * half ^ n := by rw [hei, _root_.mul_one]
  simpa only [heq, _root_.one_mul] using hlast

end TratadoAnalisis.Cauchy

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Rationals.NatEmbedding

theorem cauchy_archimedean_set (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    ∃ (n : ZFSet.{u}) (hn : n ∈ omegaTA),
      x.lt (rationalEmbedding (natRational n) (natRational_mem hn)) := by
  obtain ⟨n, h⟩ := cauchy_archimedean em x
  refine ⟨natEncode n, natEncode_mem_omegaTA n, ?_⟩
  rw [rationalEmbedding_natNumeral]
  exact h

end TratadoAnalisis.Cauchy
