import TratadoAnalisis.Chapter14.Geometric

/-! §14.9.1. Variación de las potencias y supremos en el portador conjuntista. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

theorem power_strict (h : 0 ≤ x) (k : x < y) (n : Nat) :
    powers x (n+1) < powers y (n+1) := by
  have l := (scale_lt _ _ (power_pos (lt_of_le_of_lt h k) n)).mpr k
  rw [times_comm x, times_comm y] at l
  exact lt_of_le_of_lt (mul_le_el (power_le h k.le n) h) l

theorem power_reflect (em : ∀ p : Prop, p ∨ ¬p) {n : Nat} (p : 0 ≤ y)
    (h : powers x (n+1) ≤ powers y (n+1)) : x ≤ y := by
  exact le_of_no_lt em fun e => not_lt_of_ge h (power_strict p e n)

theorem power_variation (h : 0 ≤ x) (k : x ≤ y) (l : y ≤ z) (n : Nat) :
    0 ≤ powers y (n+1) - powers x (n+1) ∧
    powers y (n+1) - powers x (n+1) ≤ num F (n+1) * powers z n * (y-x) := by
  refine ⟨(sub_nonneg_iff _ _).mpr (power_le h k _), ?_⟩
  have p := le_trans h k
  have q := le_trans p l
  have d := (sub_nonneg_iff _ _).mpr k
  induction n with
  | zero => rw [num_one, power_step, power_step, power_zero, power_zero, power_zero,
      one_times, one_times, one_times, one_times]
  | succ n ih =>
    have t := mul_le_el ih p
    have r := mul_left l (product_nn (product_nn (num_nn F (n+1)) (power_nn q n)) d)
    rw [times_swap _ (y-x) z, times_assoc _ (powers z n) z, ← power_step] at r
    rw [power_step y (n+1), power_step x (n+1),
      ← sub_chain _ (powers x (n+1) * y) _, times_comm (powers y (n+1)),
      times_comm (powers x (n+1)) y, ← times_minus, times_comm y,
      times_comm y (powers x (n+1)), ← times_minus, num_add F (n+1), num_one,
      plus_times, one_times, plus_times]
    exact add_le_add_el (le_trans t r) (mul_le_el (power_le h (le_trans k l) _) d)

theorem power_limit (h : a ⟶ᵣ x) (n : Nat) :
    (fun i => powers (a i) n) ⟶ᵣ powers x n := by
  induction n with
  | zero => exact tends_constant 1
  | succ n ih => exact ih.mul h

theorem power_above_one (h : 1 ≤ x) (n : Nat) : x ≤ powers x (n+1) := by
  have k := mul_le_el (power_le (pos_one F).le h n) (le_trans (pos_one F).le h)
  rwa [power_one, one_times] at k

theorem power_zero_base (F : OrderedFieldData.{u}) (n : Nat) :
    powers (0 : El F) (n+1) = 0 := times_zero _

theorem pos_part_sup (C : Complete F) (P : El F → Prop) (p : P 0)
    (h : ∀ y, P y → y ≤ x) :
    ∃ r : El F, (∀ y, P y → y ≤ r) ∧ (∀ b, (∀ y, P y → y ≤ b) → r ≤ b) := by
  let A := ZFSet.sep (fun v => ∃ y, v = El.val y ∧ P y) F.S
  have sub : A ⊆ F.S := fun _ hv => (ZFSet.mem_sep.mp hv).1
  have mem (y : El F) (k : P y) : y.val ∈ A := ZFSet.mem_sep.mpr ⟨y.mem, y, rfl, k⟩
  have ne : A ≠ ∅ := fun e => ZFSet.notMem_empty _ (e ▸ mem _ p)
  have ub (b : El F) (k : ∀ y, P y → y ≤ b) :
      AbstractCompleteness.Manual0008.IsUpperBound F.S A F.ord b.val := by
    refine ⟨b.mem, fun v hv => ?_⟩
    obtain ⟨y, rfl, t⟩ := (ZFSet.mem_sep.mp hv).2
    exact k y t
  obtain ⟨r, hr⟩ := C.2 A sub ne ⟨x.val, ub x h⟩
  exact ⟨⟨r, hr.1.1⟩, fun y hy => hr.1.2 _ (mem y hy), fun b hb => hr.2 _ (ub b hb)⟩

end

end TratadoAnalisis.Chapter14
