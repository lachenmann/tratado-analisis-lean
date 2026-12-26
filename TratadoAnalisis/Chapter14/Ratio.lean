import TratadoAnalisis.Chapter14.RootTest

/-! §§14.9.7–8. Control geométrico desde el primer denominador no nulo de la cola. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

def ratios (a : RealSeq F) : RealSeq F := quotient em (fun n => mag (a (n+1))) (magnitudes a)
def EventuallyNonzero (a : RealSeq F) := Eventual (fun n => a n ≠ 0)

theorem ratio_step {n : Nat} (h : a n ≠ 0) :
    mag (a n) * ratios em a n = mag (a (n+1)) := by
  rw [times_comm]
  exact quo_cancel em _ (ne_of_gt (mag_strict h))

theorem ratios_nn (a : RealSeq F) : Nonneg (ratios em a) := by
  intro n
  rcases em (mag (a n) = 0) with e | e
  · change 0 ≤ quo em _ (mag (a n))
    rw [e, quo_zero]
  · have p := lt_of_le_of_ne (mag_pos (a n)) (Ne.symm e)
    apply (scale _ _ p).mp
    rw [zero_times]
    unfold ratios quotient magnitudes
    rw [quo_cancel em _ e]
    exact mag_pos _

theorem geometric_factor (h : 0 < x) (p : 0 < y) (n : Nat) :
    ∃ d : El F, 0 < d ∧ d * powers y n = x :=
  ⟨_, mul_pos_el h (recip_pos (power_pos p n)), div_cancel _ _⟩

theorem ratio_upper (h : EventuallyNonzero a) (p : 0 < x)
    (k : Eventual (fun n => ratios em a n ≤ x)) :
    ∃ d : El F, 0 < d ∧ Eventual (fun n => mag (a n) ≤ d * powers x n) := by
  obtain ⟨N, hN⟩ := Eventual.and h k
  obtain ⟨d, hd, e⟩ := geometric_factor (mag_strict (hN N le_rfl).1) p N
  refine ⟨d, hd, N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq e.symm
  | succ n hn ih =>
    change mag (a (n+1)) ≤ d * powers x (n+1)
    rw [← ratio_step em (hN n hn).1, power_step, ← times_assoc]
    exact le_trans (mul_left (hN n hn).2 (mag_pos _)) (mul_le_el ih p.le)

theorem ratio_lower (h : EventuallyNonzero a) (p : 0 < x)
    (k : Eventual (fun n => x ≤ ratios em a n)) :
    ∃ d : El F, 0 < d ∧ Eventual (fun n => d * powers x n ≤ mag (a n)) := by
  obtain ⟨N, hN⟩ := Eventual.and h k
  obtain ⟨d, hd, e⟩ := geometric_factor (mag_strict (hN N le_rfl).1) p N
  refine ⟨d, hd, N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq e
  | succ n hn ih =>
    change d * powers x (n+1) ≤ mag (a (n+1))
    rw [← ratio_step em (hN n hn).1, power_step, ← times_assoc]
    exact le_trans (mul_le_el ih p.le) (mul_left (hN n hn).2 (mag_pos _))

include C in
theorem ratio_upper_test (h : EventuallyNonzero a) (p : 0 < x) (q : x < 1)
    (k : Eventual (fun n => ratios em a n ≤ x)) : Absolute a := by
  obtain ⟨d, _, e⟩ := ratio_upper em h p k
  have s := (geometric_iff em C (x := x)).mpr (by rwa [mag_of_nonneg p.le])
  exact domination em C e (scale_series s d)

theorem ratio_lower_test (h : EventuallyNonzero a) (p : 1 < x)
    (k : Eventual (fun n => x ≤ ratios em a n)) : ¬ a ⟶ᵣ 0 := by
  obtain ⟨d, hd, e⟩ := ratio_lower em h (lt_trans (pos_one F) p) k
  intro t
  obtain ⟨n, u, v⟩ := (e.and (t d hd)).witness
  have l := mul_left (power_le (pos_one F).le p.le n) hd.le
  rw [power_one, times_one] at l
  rw [minus_zero] at v
  exact not_lt_of_ge (le_trans l u) v

theorem ratio_root_limit (h : EventuallyNonzero a) (t : ratios em a ⟶ᵣ x) :
    roots em C a ⟶ᵣ x := by
  have z : 0 ≤ x := limit_order em (tends_constant 0) t (Eventual.all (ratios_nn em a))
  apply compare_limit
  · intro y hy
    rcases comparable y 0 with p | p
    · exact Eventual.all fun n => le_trans p (roots_nn em C a n)
    obtain ⟨q, hq, k⟩ := between_el hy
    obtain ⟨d, hd, v⟩ := ratio_lower em h (lt_of_le_of_lt p hq)
      ((t.above k).mono fun _ e => e.le)
    exact (((scaled_root_limit em C hd q).above hq).and (lower_roots em C hd q v)).mono
      fun _ e => le_trans e.1.le e.2
  · intro y hy
    obtain ⟨q, hq, k⟩ := between_el hy
    have p := lt_of_le_of_lt z hq
    obtain ⟨d, hd, v⟩ := ratio_upper em h p ((t.below hq).mono fun _ e => e.le)
    exact ((upper_roots em C hd p.le v).and ((scaled_root_limit em C hd q).below k)).mono
      fun _ e => le_trans e.1 e.2.le

include C in
theorem ratio_test (h : EventuallyNonzero a) (t : ratios em a ⟶ᵣ x) : TestResult a x := by
  have z : 0 ≤ x := limit_order em (tends_constant 0) t (Eventual.all (ratios_nn em a))
  refine ⟨z, fun l => ?_, fun l => ?_⟩
  · obtain ⟨q, hq, k⟩ := between_el l
    exact ratio_upper_test em C h (lt_of_le_of_lt z hq) k ((t.below hq).mono fun _ e => e.le)
  · obtain ⟨q, hq, k⟩ := between_el l
    have d := ratio_lower_test em h hq ((t.above k).mono fun _ e => e.le)
    exact ⟨d, divergence d⟩

end

end TratadoAnalisis.Chapter14
