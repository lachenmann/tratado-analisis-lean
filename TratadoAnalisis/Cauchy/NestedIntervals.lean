import TratadoAnalisis.Cauchy.Algebra
namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion Integers.Order
open Foundations.RelationalFunctions Rationals.Construction Rationals.Additive Rationals.TotalOrder
open RationalConvergence

def natSequence (f : Nat → CauchyQuotient.{u}) : ZFSet.{u} :=
  functionOfRelation omegaTA cauchyQuotientTA (fun N x => ∃ k : Nat, N = natEncode k ∧ x = (f k).val)

theorem natSequence_mem (f : Nat → CauchyQuotient.{u}) : natSequence f ∈ cauchyRealSequences := by
  apply functionOfRelation_mem
  intro N hN
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hN
  refine ⟨(f k).val, ⟨(f k).property, k, rfl, rfl⟩, ?_⟩
  rintro x ⟨_, l, hkl, rfl⟩
  rw [natEncode_injective hkl]

theorem natSequence_value_iff (f : Nat → CauchyQuotient.{u}) (k : Nat) {x : CauchyQuotient.{u}} :
    CauchyRealSequenceValue (natSequence f) (natEncode k) x.val ↔ x = f k := by
  constructor
  · intro h
    obtain ⟨_, _, l, hkl, hx⟩ := functionOfRelation_value_iff.mp h
    have e := natEncode_injective hkl
    subst l
    exact Subtype.ext hx
  · rintro rfl
    exact functionOfRelation_value_iff.mpr ⟨natEncode_mem_omegaTA k, (f k).property, k, rfl, rfl⟩

private theorem within_of_interval (em : ∀ p : Prop, p ∨ ¬p)
    {l u x y e : CauchyQuotient.{u}}
    (hlx : l ≤ x) (hxu : x ≤ u) (hly : l ≤ y) (hyu : y ≤ u) (hw : u - l < e) :
    WithinClassDistance x y e := by
  obtain ⟨a, ha, _⟩ := CauchyQuotient.absoluteValue_exists_unique em (x.sub y)
  refine ⟨a, ha, ?_⟩
  have hd : x - y ≤ u - l := sub_le_sub hxu hly
  have hnd : -(x - y) ≤ u - l := by
    have hh := sub_le_sub hyu hlx
    have ee : -(x-y) = y-x := by ring
    rw [ee]
    exact hh
  have hab : a ≤ u-l := by
    rcases ha.1 with rfl | rfl
    · exact hd
    · exact hnd
  exact _root_.lt_of_le_of_lt hab hw

theorem nested_lower_cauchy (em : ∀ p : Prop, p ∨ ¬p)
    (l r : Nat → CauchyQuotient.{u})
    (hlr : ∀ n, l n ≤ r n)
    (hl : ∀ n m, n ≤ m → l n ≤ l m)
    (hr : ∀ n m, n ≤ m → r m ≤ r n)
    (hw : ∀ e : CauchyQuotient.{u}, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → r n - l n < e) :
    IsCauchyInQuotient (natSequence l) := by
  refine ⟨natSequence_mem l, ?_⟩
  intro e he
  obtain ⟨N, hN⟩ := hw e he
  refine ⟨natEncode N, natEncode_mem_omegaTA N, ?_⟩
  intro m n hm hn hNm hNn x y hx hy
  obtain ⟨i, rfl⟩ := exists_natEncode_eq_of_mem hm
  obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hn
  have hi := (NatLETA_natEncode_iff N i).mp hNm
  have hj := (NatLETA_natEncode_iff N j).mp hNn
  have ex := (natSequence_value_iff l i).mp hx
  have ey := (natSequence_value_iff l j).mp hy
  subst x
  subst y
  exact within_of_interval em (hl N i hi) (le_trans (hlr i) (hr N i hi))
    (hl N j hj) (le_trans (hlr j) (hr N j hj)) (hN N (Nat.le_refl N))

theorem nested_common_boundary (em : ∀ p : Prop, p ∨ ¬p)
    (l r : Nat → CauchyQuotient.{u})
    (hlr : ∀ n, l n ≤ r n)
    (hl : ∀ n m, n ≤ m → l n ≤ l m)
    (hr : ∀ n m, n ≤ m → r m ≤ r n)
    (hw : ∀ e : CauchyQuotient.{u}, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n → r n - l n < e) :
    ∃ L : CauchyQuotient.{u}, ConvergesInQuotient (natSequence l) L ∧
      ConvergesInQuotient (natSequence r) L := by
  obtain ⟨L, hL⟩ := cauchy_sequentially_complete em (natSequence l) (nested_lower_cauchy em l r hlr hl hr hw)
  refine ⟨L, hL, natSequence_mem r, ?_⟩
  intro e he
  obtain ⟨q, hq, h0q, _, hqe⟩ := rational_positive_scale_below em e he
  obtain ⟨d, hd, h0d, hdouble⟩ := positive_half hq h0q
  let D := rationalEmbedding d hd
  have hD : CauchyQuotient.zero.lt D := by
    have hh := (rationalEmbedding_lt_iff em _ _ ratZero_mem_rationalsTA hd).mp h0d
    simpa only [rationalEmbedding_zero] using hh
  obtain ⟨N, hN⟩ := hw D hD
  obtain ⟨P, hP, ht⟩ := hL.2 D hD
  obtain ⟨K, hK, hNK, hPK⟩ := common_upper_index (natEncode_mem_omegaTA N) hP
  refine ⟨K, hK, ?_⟩
  intro n hn hKn x hx
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  have hNk := (NatLETA_natEncode_iff N k).mp (tail_index_trans hNK hKn)
  have hPk := tail_index_trans hPK hKn
  have ex := (natSequence_value_iff r k).mp hx
  subst x
  have hclose := within_of_interval em (hlr k) (le_refl (r k))
    (le_refl (l k)) (hlr k) (hN k hNk)
  have hlimit := ht (natEncode k) (natEncode_mem_omegaTA k) hPk (l k)
    ((natSequence_value_iff l k).mpr rfl)
  have hh := withinClassDistance_triangle em hclose hlimit
  change WithinClassDistance (r k) L (D.add D) at hh
  rw [rationalEmbedding_add hd hd hq hdouble] at hh
  exact withinClassDistance_mono hh hqe

end TratadoAnalisis.Cauchy
