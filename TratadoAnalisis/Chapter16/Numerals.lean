import TratadoAnalisis.Chapter16.Infinity

/-! §16.6.1. La imagen de los naturales carece de puntos de acumulación reales. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Naturals.ArithmeticBridge AbstractCompleteness.NumeralArithmetic

def numeralSet (F : OrderedFieldData.{u}) : Set (El F) := {x | ∃ n, num F n = x}

variable (em : ∀ p : Prop, p ∨ ¬p)

include em in
theorem numerals_unbounded (C : Complete F) : Unbounded (numeralSet F) .pos := by
  intro R
  obtain ⟨i, hi, t, ht, lt⟩ := complete_arch em C R.val R.mem
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hi
  have eu := numeral_unique F.laws hi ht (num_spec F N)
  rw [eu] at lt
  exact ⟨⟨num F N, N, rfl⟩, lt⟩

theorem numeral_gap {m n : Nat} (h : mag (num F m - num F n) < 1) : m ≤ n := by
  have k := ((error_lt _ _ _).mp h).2
  rw [← num_one F, ← num_add] at k
  exact Nat.le_of_not_gt fun u => (not_le_of_gt k) ((num_le F (n+1) m).mp u)

include em in
theorem numerals_no_acc (a : El F) : a ∉ derived (numeralSet F) := by
  intro h
  let r : Rad F := ⟨_, half_pos (pos_one F)⟩
  obtain ⟨x, ⟨n, rfl⟩, ne, b⟩ := acc_iff.mp h r
  obtain ⟨s, hs⟩ := neighbor_inter (ball_neighbor a r) (closed_single em (num F n) a (Ne.symm ne))
  obtain ⟨y, ⟨m, rfl⟩, _, hy⟩ := acc_iff.mp h s
  have u : mag (a - num F n) < half 1 := by rw [dist_symm]; exact b
  have t := error_add (show mag (num F m - a) < half 1 from (hs hy).1) u
  rw [sub_chain] at t
  have k := numeral_gap t
  rw [dist_symm] at t
  exact (hs hy).2 (congrArg (num F) (Nat.le_antisymm k (numeral_gap t)))

end

end TratadoAnalisis.Chapter16
