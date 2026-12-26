import TratadoAnalisis.Chapter14.Blocks

/-! §14.3. Potencias y suma geométrica por convergencia monótona. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def powers (r : El F) : RealSeq F
  | 0 => 1
  | n+1 => powers r n * r

theorem power_zero (x : El F) : powers x 0 = 1 := rfl
theorem power_step (x : El F) (n : Nat) : powers x (n+1) = powers x n * x := rfl

theorem powers_unique (h : a 0 = 1) (k : ∀ n, a (n+1) = a n * x) :
    a = powers x := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [k, ih, power_step]

theorem power_add (x : El F) (n m : Nat) :
    powers x (n+m) = powers x n * powers x m := by
  induction m with
  | zero => rw [power_zero, times_one, Nat.add_zero]
  | succ m ih => rw [Nat.add_succ, power_step, ih, times_assoc, power_step]

theorem power_mul (x y : El F) (n : Nat) :
    powers (x*y) n = powers x n * powers y n := by
  induction n with
  | zero => rw [power_zero, power_zero, power_zero, times_one]
  | succ n ih => rw [power_step, ih, times_four, ← power_step, ← power_step]

theorem power_one (F : OrderedFieldData.{u}) (n : Nat) : powers (1 : El F) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power_step, times_one, ih]

theorem power_nn (h : 0 ≤ x) (n : Nat) : 0 ≤ powers x n := by
  induction n with
  | zero => exact (pos_one F).le
  | succ n ih => exact product_nn ih h

theorem power_pos (h : 0 < x) (n : Nat) : 0 < powers x n := by
  induction n with
  | zero => exact pos_one F
  | succ n ih => exact mul_pos_el ih h

theorem power_le (h : 0 ≤ x) (k : x ≤ y) (n : Nat) : powers x n ≤ powers y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact product_le ih k h (power_nn (le_trans h k) n)

theorem power_mag (x : El F) (n : Nat) : mag (powers x n) = powers (mag x) n := by
  induction n with
  | zero => exact mag_one F
  | succ n ih => rw [power_step, mag_mul, ih, power_step]

theorem geometric_identity (x : El F) (n : Nat) :
    (1-x) * sums (powers x) n = 1 - powers x (n+1) := by
  induction n with
  | zero => rw [sums_zero, power_step, power_zero, one_times, times_one]
  | succ n ih =>
    rw [sums_step, times_plus, ih, times_comm (1-x), times_minus, times_one,
      sub_chain, power_step x (n+1)]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
theorem split_lt (x y : El F) : x < y ∨ y ≤ x :=
  (em (x < y)).imp_right (le_of_no_lt em)

include em C in
theorem powers_zero (h : mag x < 1) : powers x ⟶ᵣ 0 := by
  let b := powers (mag x)
  have p := power_nn (mag_pos x)
  have f : Falling b := by
    apply falling_steps
    intro n
    have t := mul_left h.le (p n)
    rwa [times_one] at t
  obtain ⟨l, t⟩ : Converges b := ⟨_, falling_limit em C f ⟨0, p⟩⟩
  have e : l = l * mag x :=
    limit_unique em (next_limit t) (t.mul (tends_constant (mag x)))
  have z : l * (1-mag x) = 0 * (1-mag x) := by
    rw [times_minus, times_one, ← e, sub_same, zero_times]
  have hz := times_cancel (ne_of_gt ((sub_pos_iff _ _).mpr h)) z
  rw [hz] at t
  exact squeeze_mag t (Eventual.all fun n => le_of_eq (power_mag x n))

theorem gap_ne (h : mag x < 1) : 1 - x ≠ 0 :=
  ne_of_gt ((sub_pos_iff _ _).mpr (lt_of_le_of_lt (sides x).2 h))

include em C in
theorem geometric_sum (h : mag x < 1) : SumsTo (powers x) (recip (1-x) (gap_ne h)) := by
  have t := ((tends_constant (1 : El F)).sub (next_limit (powers_zero em C h))).const_mul
    (recip (1-x) (gap_ne h))
  rw [minus_zero, times_one] at t
  apply t.congr
  apply Eventual.all
  intro n
  change recip (1-x) _ * (1 - powers x (n+1)) = _
  rw [← geometric_identity, ← times_assoc, inv_times, one_times]

theorem powers_large (h : 1 ≤ mag x) (n : Nat) : (1 : El F) ≤ mag (powers x n) := by
  rw [power_mag, ← power_one F n]
  exact power_le (pos_one F).le h n

theorem large_diverges (h : 1 ≤ mag x) : ¬ powers x ⟶ᵣ 0 := by
  intro t
  obtain ⟨n, k⟩ := (t 1 (pos_one F)).witness
  rw [minus_zero] at k
  exact not_lt_of_ge (powers_large h n) k

include em C in
theorem geometric_iff : Summable (powers x) ↔ mag x < 1 := by
  refine ⟨fun h => ?_, fun k => ⟨_, geometric_sum em C k⟩⟩
  exact (split_lt em (mag x) 1).resolve_right fun k => large_diverges k (terms_zero h)

end

end TratadoAnalisis.Chapter14
