import TratadoAnalisis.Cauchy.BisectionCompletion
import TratadoAnalisis.Cauchy.Chapter09Quotient
import TratadoAnalisis.Abstract.CompletenessEquivalences

namespace TratadoAnalisis.Cauchy.Chapter10Bisection

universe u

open Chapter09Quotient Foundations.FunctionSpace Foundations.FunctionTriple
open Foundations.RelationalFunctions Naturals.Foundational Naturals.ArithmeticBridge
open Naturals.Recursion

def statePair (p : CauchyQuotient.{u} × CauchyQuotient.{u}) : ZFSet.{u} :=
  ZFSet.pair p.1.val p.2.val

theorem statePair_mem (p : CauchyQuotient.{u} × CauchyQuotient.{u}) :
    statePair p ∈ classPairs :=
  mem_cartesianProductFoundational.mpr ⟨p.1.property, p.2.property⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u})

/-- §10.5.3. No se exige que las entradas estén ordenadas. -/
def bisectGraph : ZFSet.{u} :=
  relationGraph classPairs classPairs fun x y =>
    ∃ p, x = statePair p ∧ y = statePair (supremumBisectStep em A p)

theorem bisectGraph_isFunc : IsFuncFoundational classPairs classPairs (bisectGraph em A) := by
  apply relationGraph_isFunc
  intro x hx
  obtain ⟨l, hl, r, hr, rfl⟩ := (ZFSet.mem_sep.mp hx).2
  let p : CauchyQuotient × CauchyQuotient := (⟨l, hl⟩, ⟨r, hr⟩)
  refine ⟨_, ⟨statePair_mem (supremumBisectStep em A p), p, rfl, rfl⟩, ?_⟩
  rintro y ⟨_, ⟨s,t⟩, h, rfl⟩
  obtain ⟨hs, ht⟩ := ZFSet.pair_injective h
  rw [← (Subtype.ext hs : p.1 = s), ← (Subtype.ext ht : p.2 = t)]

def bisectFunction : ZFSet.{u} := functionTriple classPairs classPairs (bisectGraph em A)

theorem bisectFunction_isFunction :
    IsFunctionTriple classPairs classPairs (bisectFunction em A) :=
  ⟨_, rfl, bisectGraph_isFunc em A⟩

theorem bisectFunction_value (p : CauchyQuotient.{u} × CauchyQuotient.{u}) :
    FunctionValue classPairs classPairs (bisectFunction em A) (statePair p)
      (statePair (supremumBisectStep em A p)) :=
  (functionValue_iff_graph rfl).mpr
    (mem_relationGraph_iff.mpr ⟨statePair_mem p, statePair_mem _, p, rfl, rfl⟩)

theorem bisectFunction_branches (l r : CauchyQuotient.{u}) :
    (IsUpperBound A (cauchyMidpoint l r) →
      FunctionValue classPairs classPairs (bisectFunction em A) (statePair (l,r))
        (statePair (l, cauchyMidpoint l r))) ∧
    (¬ IsUpperBound A (cauchyMidpoint l r) →
      FunctionValue classPairs classPairs (bisectFunction em A) (statePair (l,r))
        (statePair (cauchyMidpoint l r, r))) := by
  constructor
  · intro h
    simpa only [supremumBisectStep, conditionalClass_of_true em _ _ h] using
      bisectFunction_value em A (l,r)
  · intro h
    simpa only [supremumBisectStep, conditionalClass_of_false em _ _ h] using
      bisectFunction_value em A (l,r)

variable (a b : CauchyQuotient.{u})

/-- §10.5.4. El grafo recursivo de §1.3.7 tiene exactamente los estados históricos. -/
theorem recursion_value_iff (k : Nat) (y : ZFSet.{u}) :
    ZFSet.pair (natEncode k) y ∈
      globalRecursionGraph classPairs (statePair (a-1,b)) (bisectGraph em A) ↔
      y = statePair (supremumBisectState em A a b k) := by
  have h : ZFSet.pair (natEncode k) (statePair (supremumBisectState em A a b k)) ∈
      globalRecursionGraph classPairs (statePair (a-1,b)) (bisectGraph em A) := by
    induction k with
    | zero => exact globalRecursionGraph_zero (statePair_mem _)
    | succ k ih =>
      exact globalRecursionGraph_succ (statePair_mem _) (bisectGraph_isFunc em A)
        (natEncode_mem_omegaTA k) ih ((functionValue_iff_graph rfl).mp
          (bisectFunction_value em A (supremumBisectState em A a b k)))
  exact ⟨fun hy => funcFoundational_pair_value_unique
    (globalRecursionGraph_isFunc (statePair_mem _) (bisectGraph_isFunc em A))
    (natEncode_mem_omegaTA k) hy h, fun e => e.symm ▸ h⟩

def IsBisectPair (p : ZFSet.{u} × ZFSet.{u}) : Prop :=
  p.1 ∈ cauchyRealSequences ∧ p.2 ∈ cauchyRealSequences ∧
  CauchyRealSequenceValue p.1 ∅ (a-1).val ∧ CauchyRealSequenceValue p.2 ∅ b.val ∧
  ∀ n ∈ omegaTA, ∀ l r l' r' : ZFSet.{u},
    CauchyRealSequenceValue p.1 n l → CauchyRealSequenceValue p.2 n r →
    FunctionValue classPairs classPairs (bisectFunction em A) (ZFSet.pair l r) (ZFSet.pair l' r') →
    CauchyRealSequenceValue p.1 (succ n) l' ∧ CauchyRealSequenceValue p.2 (succ n) r'

theorem bisectPair_existsUnique : ∃! p, IsBisectPair em A a b p := by
  refine ⟨(supremumLowerSequence em A a b, supremumUpperSequence em A a b),
    ⟨supremumLowerSequence_mem em A a b, supremumUpperSequence_mem em A a b,
      (natSequence_value_iff (supremumLower em A a b) 0 (x := a-1)).mpr rfl,
      (natSequence_value_iff (supremumUpper em A a b) 0 (x := b)).mpr rfl, ?_⟩, ?_⟩
  · intro n hn l r s t hl hr hstep
    obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
    have el := cauchyRealSequenceValue_unique (supremumLowerSequence_mem em A a b) hn hl
      ((natSequence_value_iff (supremumLower em A a b) k).mpr rfl)
    have er := cauchyRealSequenceValue_unique (supremumUpperSequence_mem em A a b) hn hr
      ((natSequence_value_iff (supremumUpper em A a b) k).mpr rfl)
    subst l r
    have hnext := globalRecursionGraph_succ (statePair_mem (a-1,b)) (bisectGraph_isFunc em A) hn
      ((recursion_value_iff em A a b k _).mpr rfl)
      ((functionValue_iff_graph rfl).mp hstep)
    obtain ⟨es, et⟩ := ZFSet.pair_injective ((recursion_value_iff em A a b (k+1) _).mp hnext)
    subst s t
    exact ⟨(natSequence_value_iff (supremumLower em A a b) (k+1)).mpr rfl,
      (natSequence_value_iff (supremumUpper em A a b) (k+1)).mpr rfl⟩
  · rintro ⟨l,r⟩ ⟨hl,hr,hl0,hr0,hstep⟩
    have h : ∀ k : Nat, CauchyRealSequenceValue l (natEncode k) (supremumLower em A a b k).val ∧
        CauchyRealSequenceValue r (natEncode k) (supremumUpper em A a b k).val := by
      intro k
      induction k with
      | zero => exact ⟨hl0,hr0⟩
      | succ k ih =>
        exact hstep _ (natEncode_mem_omegaTA k) _ _ _ _ ih.1 ih.2
          (bisectFunction_value em A (supremumBisectState em A a b k))
    apply Prod.ext
    · apply (function_eq_iff_values hl (supremumLowerSequence_mem em A a b)).mpr
      intro n hn x y hx hy
      obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
      exact (functionValue_unique hl hn hx (h k).1).trans (functionValue_unique
        (supremumLowerSequence_mem em A a b) hn
        ((natSequence_value_iff (supremumLower em A a b) k).mpr rfl) hy)
    · apply (function_eq_iff_values hr (supremumUpperSequence_mem em A a b)).mpr
      intro n hn x y hx hy
      obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
      exact (functionValue_unique hr hn hx (h k).2).trans (functionValue_unique
        (supremumUpperSequence_mem em A a b) hn
        ((natSequence_value_iff (supremumUpper em A a b) k).mpr rfl) hy)

/-- §10.5.5. La desigualdad es estricta porque solo el extremo derecho es cota. -/
theorem strict_gap (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    supremumLower em A a b n < supremumUpper em A a b n ∧
      0 < supremumUpper em A a b n - supremumLower em A a b n := by
  obtain ⟨hl, hr, hle⟩ := supremumBisect_invariants em a b ha hb n
  have hlt : supremumLower em A a b n < supremumUpper em A a b n :=
    ⟨hle, fun h => hl (h.symm ▸ hr)⟩
  exact ⟨hlt, sub_nonneg.mpr hle, fun e => hlt.2 (sub_eq_zero.mp e.symm).symm⟩

/-- Estimación auxiliar de §10.5.6, válida incluso en el índice cero. -/
theorem numeral_mul_width_le (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    CauchyQuotient.natNumeral n * (supremumUpper em A a b n - supremumLower em A a b n)
      ≤ b - (a - 1) := by
  have hle : CauchyQuotient.natNumeral.{u} n ≤ 2 ^ n := by
    rw [CauchyQuotient.numeral_eq_natCast]
    exact le_trans (natCast_le_of_le n (n+1) (Nat.le_succ n)) (nat_succ_le_two_pow n)
  refine le_trans (mul_le_mul_of_nonneg_right hle (strict_gap em A a b ha hb n).2.le) ?_
  rw [supremumBisect_width em a b ha hb, mul_left_comm, ← mul_pow, two_mul_half,
    one_pow, mul_one]

theorem width_eventually_positive_lt (ha : a.val ∈ A) (hb : IsUpperBound A b)
    (e : CauchyQuotient.{u}) (he : 0 < e) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      0 < supremumUpper em A a b n - supremumLower em A a b n ∧
      supremumUpper em A a b n - supremumLower em A a b n < e := by
  obtain ⟨N,hN⟩ := supremumBisect_width_eventually_lt em a b ha hb e he
  exact ⟨N, fun n hn => ⟨(strict_gap em A a b ha hb n).2, hN n hn⟩⟩

/-- §10.5.8. La unicidad solo usa la antisimetría del cociente. -/
theorem supremum_unique {x y : CauchyQuotient.{u}} (hx : IsSupremum A x)
    (hy : IsSupremum A y) : x = y :=
  CauchyQuotient.le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)

include em in
theorem supremum_of_ne_empty (hA : A ⊆ cauchyQuotientTA) (hne : A ≠ ∅)
    (hb : ∃ b : CauchyQuotient.{u}, IsUpperBound A b) :
    ∃! x : CauchyQuotient.{u}, IsSupremum A x := by
  obtain ⟨x,hx⟩ := cauchy_supremum_property em A (fun _ hx => hA hx)
    (AbstractCompleteness.Equivalences.ne_empty_implies_inhabited em hne) hb
  exact ⟨x,hx,fun _ hy => supremum_unique A hy hx⟩

end TratadoAnalisis.Cauchy.Chapter10Bisection
