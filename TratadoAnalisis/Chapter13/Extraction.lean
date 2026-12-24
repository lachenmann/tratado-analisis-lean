import TratadoAnalisis.Chapter13.Selectors

/-! §13.10.2–3. Se calculan los predicados de los índices mínimos por recursión
en la precisión. La existencia es lógica, no un algoritmo para probar visitas. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.ArithmeticBridge AbstractCompleteness.NumeralArithmetic

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

theorem numeral_pos (F : OrderedFieldData.{u}) (n : Nat) : 0 < num F (n + 1) := by
  rw [← num_zero F, lt_iff_le_not_ge, ← num_le, ← num_le]
  exact ⟨Nat.zero_le _, Nat.not_succ_le_zero n⟩

def radius (F : OrderedFieldData.{u}) : RealSeq F :=
  fun k => recip (num F (k + 1)) (ne_of_gt (numeral_pos F k))

theorem radius_pos (F : OrderedFieldData.{u}) (n : Nat) : 0 < radius F n :=
  recip_pos (numeral_pos F n)

theorem reciprocal_lt {x y : El F} (hx : 0 < x) (hy : 0 < y)
    (h : recip x (ne_of_gt hx) < y) : recip y (ne_of_gt hy) < x := by
  have t := (scale_lt _ _ hx).mpr h
  rw [times_comm (recip _ _), times_recip, times_comm] at t
  apply (scale_lt _ _ hy).mp
  rw [times_comm (recip _ _), times_recip]
  exact t

variable (em : ∀ p : Prop, p ∨ ¬p)
include em in
theorem radius_zero (C : Complete F) : radius F ⟶ᵣ 0 := by
  intro ε e
  let v := recip ε (ne_of_gt e)
  obtain ⟨i, hi, t, ht, lt⟩ := complete_arch em C v.val v.mem
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hi
  have eu := numeral_unique F.laws hi ht (num_spec F N)
  rw [eu] at lt
  have k : v < num F N := lt
  refine ⟨N, fun n hn => ?_⟩
  change mag (radius F n - 0) < ε
  rw [minus_zero, mag_of_nonneg (radius_pos F n).le]
  exact reciprocal_lt e (numeral_pos F n)
    (lt_of_lt_of_le k ((num_le F N (n+1)).mp (Nat.le.step hn)))

def LeastIndex (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → n ≤ m

include em in
theorem least_unique {P : Nat → Prop} (h : ∃ n, P n) : ∃! n, LeastIndex P n := by
  have aux : ∀ n, P n → ∃ k, LeastIndex P k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      rcases em (∃ m, m < n ∧ P m) with t | t
      · obtain ⟨m, l, hm⟩ := t
        exact ih m l hm
      exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun l => t ⟨m, l, hm⟩)⟩
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := aux n hn
  exact ⟨k, hk, fun j hj => Nat.le_antisymm (hj.2 k hk.1) (hk.2 j hj.1)⟩

def picks (P : Nat → Nat → Prop) : Nat → Nat → Prop
  | 0, n => LeastIndex (P 0) n
  | k + 1, n => ∃ m, picks P k m ∧ LeastIndex (fun j => m < j ∧ P (k+1) j) n

variable {P : Nat → Nat → Prop}

include em in
theorem picks_unique (late : ∀ k N : Nat, ∃ n, N ≤ n ∧ P k n) (k : Nat) :
    ∃! n, picks P k n := by
  induction k with
  | zero =>
    obtain ⟨n, _, h⟩ := late 0 0
    exact least_unique em (P := P 0) ⟨n, h⟩
  | succ k ih =>
    obtain ⟨m, hm, hu⟩ := ih
    obtain ⟨n, hn, h⟩ := late (k+1) (m+1)
    obtain ⟨j, hj, uniq⟩ := least_unique em (P := fun i => m < i ∧ P (k+1) i) ⟨n, hn, h⟩
    refine ⟨j, ⟨m, hm, hj⟩, ?_⟩
    rintro l ⟨t, ht, s⟩
    obtain rfl := hu t ht
    exact uniq l s

theorem picks_hit {k n : Nat} (h : picks P k n) : P k n := by
  cases k with
  | zero => exact h.1
  | succ k =>
    obtain ⟨_, _, t⟩ := h
    exact t.1.2

include em in
theorem least_selector (late : ∀ k N : Nat, ∃ n, N ≤ n ∧ P k n) :
    ∃ φ : Selector.{u}, ∀ k n, AtIndex φ.fn k n ↔ picks P k n := by
  apply selector_of_rule _ (picks_unique em late)
  intro i j m n ij a b
  induction j generalizing n with
  | zero => exact (Nat.not_lt_zero i ij).elim
  | succ j ih =>
    obtain ⟨t, ht, h⟩ := b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with l | rfl
    · exact Nat.lt_trans (ih l ht) h.1.1
    · have eq := (picks_unique em late _).unique a ht
      exact eq.symm ▸ h.1.1

end

end TratadoAnalisis.Chapter13
