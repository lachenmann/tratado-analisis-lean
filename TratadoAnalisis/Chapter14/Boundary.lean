import TratadoAnalisis.Chapter14.Ratio

/-! §§14.6.5, 14.9.9 y 14.12. Casos frontera de la comparación, razón y raíz. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def telescopic (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => radius F n * radius F (n+1)

theorem telescopic_pos (F : OrderedFieldData.{u}) (n : Nat) : 0 < telescopic F n :=
  mul_pos_el (radius_pos F n) (radius_pos F (n+1))

theorem harmonic_step (F : OrderedFieldData.{u}) (n : Nat) :
    num F (n+1) * radius F (n+1) = 1 - radius F (n+1) := by
  apply plus_cancel (z := radius F (n+1))
  have k := radius_cancel F (n+1)
  rw [num_add F (n+1) 1, num_one, plus_times, one_times] at k
  rw [minus_plus, k]

theorem telescopic_eq (F : OrderedFieldData.{u}) (n : Nat) :
    telescopic F n = radius F n - radius F (n+1) := by
  have e := congrArg (fun y => radius F n * y) (harmonic_step F n)
  change radius F n * (num F (n+1) * _) = radius F n * (1 - _) at e
  rw [← times_assoc, times_comm (radius F n), radius_cancel, one_times,
    times_minus, times_one] at e
  apply plus_cancel (z := radius F (n+1))
  rw [minus_plus, plus_comm, e, telescopic, minus_plus]

theorem harmonic_first (F : OrderedFieldData.{u}) : radius F 0 = 1 := by
  have e := radius_cancel F 0
  rwa [num_one, one_times] at e

theorem telescopic_sums (F : OrderedFieldData.{u}) :
    sums (telescopic F) = constant 1 - (fun n => radius F (n+1)) := by
  funext n
  change sums (telescopic F) n = 1 - radius F (n+1)
  induction n with
  | zero => rw [sums_zero, telescopic_eq, harmonic_first]
  | succ n ih => rw [sums_step, ih, telescopic_eq, sub_chain]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem telescopic_sum : SumsTo (telescopic F) 1 := by
  rw [SumsTo, telescopic_sums]
  have t := (tends_constant 1).sub (next_limit (radius_zero em C))
  rwa [minus_zero] at t

theorem ratios_unique (p : ∀ n, 0 < a n) (n : Nat) (e : a n * x = a (n+1)) :
    ratios em a n = x := by
  have t := ratio_step em (ne_of_gt (p n))
  rw [mag_of_nonneg (p n).le, mag_of_nonneg (p (n+1)).le] at t
  apply times_cancel (ne_of_gt (p n))
  rw [times_comm, times_comm x, t, e]

theorem quotient_one (a : RealSeq F) : quotient em a (constant 1) = a := by
  funext n
  have t := quo_cancel em (a n) (ne_of_gt (pos_one F))
  rwa [times_one] at t

/- Dos numeradores con cociente nulo en el límite y el mismo denominador divergente. -/
include C in
theorem zero_comparison_examples :
    let b := constant (1 : El F)
    let a := powers (halfUnit F)
    Diverges b ∧ (quotient em a b ⟶ᵣ 0 ∧ Summable a) ∧
    (quotient em (radius F) b ⟶ᵣ 0 ∧ Diverges (radius F)) := by
  have l : halfUnit F < 1 := by
    have t := half_lt (pos_one F)
    rwa [half, one_times] at t
  have k : mag (halfUnit F) < 1 := by rwa [mag_of_nonneg (halfUnit_pos F).le]
  dsimp only
  rw [quotient_one, quotient_one]
  exact ⟨nonzero_limit em (tends_constant 1) (ne_of_gt (pos_one F)),
    ⟨powers_zero em C k, (geometric_iff em C).mpr k⟩, radius_zero em C, harmonic_diverges F⟩

theorem harmonic_ratio (F : OrderedFieldData.{u}) (n : Nat) :
    ratios em (radius F) n = 1 - radius F (n+1) := by
  apply ratios_unique em (radius_pos F)
  rw [← harmonic_step, ← times_assoc, times_comm (radius F n), radius_cancel, one_times]

include C in
theorem harmonic_ratio_limit : ratios em (radius F) ⟶ᵣ 1 := by
  have h := (tends_constant 1).sub (next_limit (radius_zero em C))
  rw [minus_zero] at h
  exact h.congr (Eventual.all fun n => (harmonic_ratio em F n).symm)

theorem telescopic_ratio (F : OrderedFieldData.{u}) (n : Nat) :
    ratios em (telescopic F) n =
      ratios em (radius F) n * ratios em (radius F) (n+1) := by
  apply ratios_unique em (telescopic_pos F)
  have e (k : Nat) : radius F k * ratios em (radius F) k = radius F (k+1) := by
    have r := ratio_step em (ne_of_gt (radius_pos F k))
    rwa [mag_of_nonneg (radius_pos F k).le, mag_of_nonneg (radius_pos F (k+1)).le] at r
  rw [telescopic, times_four, e, e]
  rfl

include C in
theorem telescopic_ratio_limit : ratios em (telescopic F) ⟶ᵣ 1 := by
  have h := harmonic_ratio_limit em C
  have t := h.mul (next_limit h)
  rw [times_one] at t
  exact t.congr (Eventual.all fun n => (telescopic_ratio em F n).symm)

def AtBoundary (a : RealSeq F) :=
  (∀ n, 0 < a n) ∧ ratios em a ⟶ᵣ 1 ∧ roots em C a ⟶ᵣ 1 ∧
  ∃ h : Bounded (roots em C a), limSup em C h = 1

theorem at_boundary (p : ∀ n, 0 < a n) (t : ratios em a ⟶ᵣ 1) : AtBoundary em C a := by
  have r := ratio_root_limit em C (Eventual.all fun n => ne_of_gt (p n)) t
  exact ⟨p, t, r, r.bounded, (extreme_values em C r.bounded r).2⟩

theorem boundary_examples :
    (AtBoundary em C (radius F) ∧ Diverges (radius F)) ∧
    (AtBoundary em C (telescopic F) ∧ SumsTo (telescopic F) 1 ∧ Absolute (telescopic F)) := by
  have t := telescopic_sum em C
  refine ⟨⟨at_boundary em C (radius_pos F) (harmonic_ratio_limit em C), harmonic_diverges F⟩,
    at_boundary em C (telescopic_pos F) (telescopic_ratio_limit em C), t, ?_⟩
  rw [Absolute, magnitudes_eq (show Nonneg (telescopic F) from fun n => (telescopic_pos F n).le)]
  exact ⟨1, t⟩

end

end TratadoAnalisis.Chapter14
