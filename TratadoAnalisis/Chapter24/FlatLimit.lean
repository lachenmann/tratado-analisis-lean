import TratadoAnalisis.Chapter24.FlatBase

/-! §24.9.7. Cada producto de la función plana por una potencia del recíproco tiene derivada cero en el origen. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
variable {x : LinePoint F}
include em C

theorem flat_domination (h : 0 < x.val) (n : Nat) :
    flat em C x * powers (invLine em F x * invLine em F x) n ≤ facReal F n := by
  let y : LinePoint F := ⟨invLine em F x * invLine em F x, trivial⟩
  have p := invLine_pos em h
  have k := auxExp_bound em C (x := y) (mul_pos_el p p).le n
  have t := mul_le_el k (fac_positive F n).le
  rw [times_swap, invFac_cancel, one_times] at t
  have u := mul_left t (flat_pos em C h).le
  change _ ≤ flat em C x * (auxDen em C x * facReal F n) at u
  rw [← times_assoc, flat_cancel em C h, one_times] at u
  exact u

theorem flat_decay (h : 0 < x.val) (n : Nat) :
    flat em C x ≤ facReal F n * powers (x.val*x.val) n := by
  have k := invLine_pos em h
  apply (Chapter12.scale _ _ (power_pos (mul_pos_el k k) n)).mp
  have t : x.val * invLine em F x = 1 := by rw [invLine_eq em h, times_recip]
  rw [times_assoc (facReal F n), ← power_mul, times_four, t, times_one, power_one, times_one]
  exact flat_domination em C h n

theorem flat_term_bound (h : 0 < x.val) (u : x.val ≤ 1) (n : Nat) :
    flatTerm em C n x ≤ facReal F (n+1) * x.val := by
  have p := invLine_pos em h
  have e : x.val * invLine em F x = 1 := by rw [invLine_eq em h, times_recip]
  have t := mul_le_el u p.le
  rw [e, one_times] at t
  have k := mul_left t p.le
  rw [times_one] at k
  have z := mul_left (power_le p.le k (n+1)) (flat_pos em C h).le
  apply (Chapter12.scale _ _ p).mp
  rw [times_assoc (facReal F _), e, times_one, ← flat_step]
  exact le_trans z (flat_domination em C h _)

theorem flat_term_origin (h : x.val = 0) (n : Nat) : Deriv (flatTerm em C n) x 0 := by
  refine deriv_iff.mpr ⟨whole_acc _, fun ε => ?_⟩
  let K : Rad F := ⟨_, fac_positive F (n+2)⟩
  obtain ⟨r, r1, r2⟩ := common_radius (unitRad F) (dividedRadius ε K)
  refine ⟨r, fun y hy => ?_⟩
  let z : LinePoint F := ⟨y.val, trivial⟩
  have e : slope (flatTerm em C n) x y = flatTerm em C (n+1) z := by
    apply (slope_eq _ _ _).mpr
    change (z.val - x.val) * flatTerm em C (n+1) z = flatTerm em C n z - flatTerm em C n x
    rw [h, minus_zero, flat_term_zero em C (le_of_eq h), minus_zero, flat_step]
    have ne : z.val ≠ 0 := fun v => y.property.2 (show y.val = x.val from v.trans h.symm)
    have t : z.val * invLine em F z = 1 := by
      rw [invLine, quo_value em _ ne, one_times, times_recip]
    change z.val * (flatTerm em C n z * invLine em F z) = flatTerm em C n z
    rw [times_comm, times_swap, times_assoc, t, times_one]
  change mag (slope (flatTerm em C n) x y - 0) < ε.val
  rw [e, minus_zero]
  rcases split_lt em 0 z.val with p | p
  · have q : z.val < r.val := by
      change mag (z.val - x.val) < r.val at hy
      rwa [h, minus_zero, mag_of_nonneg p.le] at hy
    have t : 0 < flatTerm em C (n+1) z :=
      mul_pos_el (flat_pos em C p) (power_pos (invLine_pos em p) (n+1))
    rw [mag_of_nonneg t.le]
    exact lt_of_le_of_lt (flat_term_bound em C p (le_trans q.le r1) (n+1))
      (scaled_error (K := K) (ε := ε) le_rfl (lt_of_lt_of_le q r2) p.le)
  · rw [flat_term_zero em C p, mag_zero]
    exact ε.property

end

end TratadoAnalisis.Chapter24
