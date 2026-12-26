import TratadoAnalisis.Chapter14.Series

/-! §§14.2, 14.5–6. Comparación finita y divergencia armónica por bloques. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

theorem one_times (x : El F) : 1 * x = x := (times_comm _ _).trans (times_one _)
theorem zero_times (x : El F) : 0 * x = 0 := (times_comm _ _).trans (times_zero _)
theorem inv_times (h : x ≠ 0) : recip x h * x = 1 :=
  (times_comm _ _).trans (times_recip h)

theorem product_nn (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ x * y := by
  have t := mul_le_el h k
  rwa [zero_times] at t

theorem mul_left (h : x ≤ y) (k : 0 ≤ z) : z * x ≤ z * y := by
  rw [times_comm z, times_comm z]
  exact mul_le_el h k

theorem product_le {w : El F} (h : x ≤ y) (k : z ≤ w) (p : 0 ≤ z) (q : 0 ≤ y) :
    x*z ≤ y*w := le_trans (mul_le_el h p) (mul_left k q)

theorem add_bound (x : El F) (h : 0 ≤ y) : x ≤ x + y := by
  have t := add_le_add_el (le_refl x) h
  rwa [plus_zero] at t

theorem num_nn (F : OrderedFieldData.{u}) (n : Nat) : 0 ≤ num F n := by
  rw [← num_zero F, ← num_le]
  exact Nat.zero_le n

theorem mag_zero (F : OrderedFieldData.{u}) : mag (0 : El F) = 0 := mag_of_nonneg le_rfl
theorem mag_one (F : OrderedFieldData.{u}) : mag (1 : El F) = 1 := mag_of_nonneg (pos_one F).le

theorem mag_strict (h : x ≠ 0) : 0 < mag x := by
  apply lt_of_le_of_ne (mag_pos _)
  intro e
  obtain ⟨l, r⟩ := sides x
  have z : -(0 : El F) = 0 := (neg_eq (plus_zero (0 : El F))).symm
  rw [← e, z] at l
  rw [← e] at r
  exact h (le_antisymm r l)

theorem reindex {f : Nat → Nat} (h : a ⟶ᵣ x) (k : ∀ n, n ≤ f n) :
    (fun n => a (f n)) ⟶ᵣ x := by
  intro ε e
  obtain ⟨N, t⟩ := h ε e
  exact ⟨N, fun n hn => t (f n) (le_trans hn (k n))⟩

theorem next_limit (h : a ⟶ᵣ x) : (fun n => a (n+1)) ⟶ᵣ x :=
  reindex h Nat.le_succ

theorem sums_add (a b : RealSeq F) : sums (a+b) = sums a + sums b := by
  symm
  apply sums_unique
  · rfl
  intro n
  exact plus_four _ _ _ _

theorem sums_scale (x : El F) (a : RealSeq F) : sums (constant x * a) = constant x * sums a := by
  symm
  apply sums_unique
  · rfl
  intro n
  exact times_plus x _ _

theorem sums_le {m : Nat} (h : ∀ k, k ≤ m → a k ≤ b k) : sums a m ≤ sums b m := by
  induction m with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    exact add_le_add_el (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h _ le_rfl)

theorem blocks_le {n m : Nat} (l : n ≤ m)
    (h : ∀ k, n < k → k ≤ m → a k ≤ b k) : block a n m ≤ block b n m := by
  induction m, l using Nat.le_induction with
  | base => rw [block_same, block_same]
  | succ m hm ih =>
    rw [block_step, block_step]
    exact add_le_add_el (ih fun k hk t => h k hk (Nat.le_succ_of_le t))
      (h _ (Nat.succ_le_succ hm) le_rfl)

theorem block_const (x : El F) (n d : Nat) :
    block (constant x) n (n+d) = num F d * x := by
  induction d with
  | zero => rw [Nat.add_zero, block_same, num_zero, zero_times]
  | succ d ih =>
    rw [Nat.add_succ, block_step, ih, num_add, num_one, plus_times, one_times]
    rfl

theorem block_lower {n d : Nat} (h : ∀ k, n < k → k ≤ n+d → x ≤ a k) :
    num F d * x ≤ block a n (n+d) := by
  rw [← block_const x n]
  exact blocks_le (Nat.le_add_right _ _) h

theorem block_upper {n d : Nat} (h : ∀ k, n < k → k ≤ n+d → a k ≤ x) :
    block a n (n+d) ≤ num F d * x := by
  rw [← block_const x n]
  exact blocks_le (Nat.le_add_right _ _) h

theorem radius_cancel (F : OrderedFieldData.{u}) (n : Nat) :
    num F (n+1) * radius F n = 1 := times_recip _

theorem radius_falling (F : OrderedFieldData.{u}) : Falling (radius F) := by
  intro i j h
  apply (scale _ _ (numeral_pos F i)).mp
  rw [times_comm, times_comm (radius F i), radius_cancel, ← radius_cancel F j]
  exact mul_le_el ((num_le _ _ _).mp (Nat.succ_le_succ h)) (radius_pos F j).le

theorem radius_double (F : OrderedFieldData.{u}) (n : Nat) :
    num F (n+1) * radius F (2*n+1) = halfUnit F := by
  apply times_cancel (ne_of_gt (two_pos F))
  rw [times_swap, times_plus, times_one, ← num_add,
    show n+1+(n+1) = 2*n+1+1 by omega, radius_cancel]
  exact (inv_times _).symm

def harmonicBlock (F : OrderedFieldData.{u}) (n : Nat) := block (radius F) n (2*n+1)

theorem harmonic_bounds (F : OrderedFieldData.{u}) (n : Nat) :
    halfUnit F ≤ harmonicBlock F n ∧ harmonicBlock F n ≤ 1 := by
  unfold harmonicBlock
  rw [show 2*n+1 = n+(n+1) by omega]
  constructor
  · rw [← radius_double F n]
    exact block_lower fun k _ hk => radius_falling F (by omega)
  · rw [← radius_cancel F n]
    exact block_upper fun k h _ => radius_falling F h.le

theorem harmonic_diverges (F : OrderedFieldData.{u}) : Diverges (radius F) := by
  intro h
  obtain ⟨n, k⟩ := small_blocks h _ (halfUnit_pos F)
  exact not_lt_of_ge (le_trans (harmonic_bounds F n).1 (sides _).2)
    (k n (2*n+1) le_rfl (by omega))

end

end TratadoAnalisis.Chapter14
