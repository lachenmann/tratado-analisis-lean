import TratadoAnalisis.Chapter14.Roots

/-! §14.9.5. Raíces de constantes positivas y cotas geométricas. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

def constantRoots (h : 0 ≤ x) : RealSeq F
  | 0 => 1
  | n+1 => root em C h n

theorem const_pow (h : 0 ≤ x) (n : Nat) :
    powers (constantRoots em C h (n+1)) (n+1) = x := (root_spec em C h n).2

theorem const_nn (h : 0 ≤ x) : Nonneg (constantRoots em C h) := by
  rintro (_ | n)
  · exact (pos_one F).le
  · exact (root_spec em C h n).1

theorem compare_limit (h : ∀ y, y < x → Eventual (fun n => y ≤ a n))
    (k : ∀ y, x < y → Eventual (fun n => a n ≤ y)) : a ⟶ᵣ x := by
  apply tends_between.mpr
  intro ε e
  obtain ⟨p, hp, lp⟩ := between_el (sub_small x e)
  obtain ⟨q, hq, lq⟩ := between_el (lt_plus x e)
  exact ((h p lp).and (k q hq)).mono fun _ t =>
    ⟨lt_of_lt_of_le hp t.1, lt_of_le_of_lt t.2 lq⟩

theorem positive_indices : Eventual (fun n : Nat => 0 < n) := ⟨1, fun _ h => h⟩

theorem const_root_limit (h : 0 < x) : constantRoots em C h.le ⟶ᵣ 1 := by
  apply compare_limit
  · intro y hy
    rcases comparable y 0 with p | p
    · exact Eventual.all fun n => le_trans p (const_nn em C h.le n)
    have t := powers_zero em C (x := y) (by rwa [mag_of_nonneg p])
    apply (positive_indices.and (t.below h)).mono
    rintro (_ | n) ⟨hn, u⟩
    · exact (Nat.lt_irrefl 0 hn).elim
    · apply power_reflect em (n := n) (const_nn em C h.le _)
      rw [const_pow]
      exact u.le
  · intro y hy
    have p := lt_trans (pos_one F) hy
    let z := recip y (ne_of_gt p)
    have l : mag z < 1 := by
      rw [mag_of_nonneg (recip_pos p).le, ← scale_lt _ _ p, inv_times, one_times]
      exact hy
    have t := (powers_zero em C l).const_mul x
    rw [times_zero] at t
    apply (positive_indices.and (t.below (pos_one F))).mono
    rintro (_ | n) ⟨hn, u⟩
    · exact (Nat.lt_irrefl 0 hn).elim
    · apply power_reflect em (n := n) p.le
      rw [const_pow]
      apply (scale _ _ (power_pos (recip_pos p) (n+1))).mp
      rw [← power_mul, times_recip, power_one]
      exact u.le

theorem scaled_root_limit (h : 0 < x) (y : El F) :
    constantRoots em C h.le * constant y ⟶ᵣ y := by
  have t := (const_root_limit em C h).mul (tends_constant y)
  rwa [one_times] at t

theorem upper_roots (h : 0 < x) (k : 0 ≤ y)
    (b : Eventual (fun n => mag (a n) ≤ x * powers y n)) :
    Eventual (fun n => roots em C a n ≤ constantRoots em C h.le n * y) := by
  apply (positive_indices.and b).mono
  rintro (_ | n) ⟨hn, v⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · apply power_reflect em (n := n) (product_nn (const_nn em C h.le _) k)
    rwa [roots_pow, power_mul, const_pow]

theorem lower_roots (h : 0 < x) (y : El F)
    (b : Eventual (fun n => x * powers y n ≤ mag (a n))) :
    Eventual (fun n => constantRoots em C h.le n * y ≤ roots em C a n) := by
  apply (positive_indices.and b).mono
  rintro (_ | n) ⟨hn, v⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · apply power_reflect em (n := n) (roots_nn em C a _)
    rwa [roots_pow, power_mul, const_pow]

end

end TratadoAnalisis.Chapter14
