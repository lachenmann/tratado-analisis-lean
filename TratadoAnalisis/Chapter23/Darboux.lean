import TratadoAnalisis.Chapter23.Integration
import TratadoAnalisis.Chapter21.Exact

/-! §23.4.1. Perturbación de las sumas extremas sobre la misma partición. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Chapter21

variable {a b η l u i j : El F} {f g : RFun D} {p : Partition a b}

theorem darboux_delta (hf : Darboux f p l u) (hg : Darboux g p i j)
    (h : ∀ x, f x - g x ≤ η) : l-i ≤ η*(b-a) ∧ u-j ≤ η*(b-a) := by
  induction hf generalizing i j with
  | @leaf a b m M k t =>
    cases hg with
    | @leaf _ _ n N _ w =>
      have low : m - n ≤ η := by
        have z := w.inf (m-η) (fun x hx => by
          rw [sub_le_iff, plus_comm]
          exact le_trans (t.bounds x hx).1 ((sub_le_iff _ _ _).mp (h x)))
        apply (sub_le_iff _ _ _).mpr
        rw [plus_comm]
        exact (sub_le_iff _ _ _).mp z
      have high : M - N ≤ η := by
        apply (sub_le_iff _ _ _).mpr
        exact t.sup _ (fun x hx => le_trans ((sub_le_iff _ _ _).mp (h x))
          (add_le_add_el le_rfl (w.bounds x hx).2))
      have q := (sub_nonneg_iff _ _).mpr k.le
      constructor
      · have r := mul_le_el low q
        rwa [times_comm (m-n), times_minus, times_comm _ m, times_comm _ n] at r
      · have r := mul_le_el high q
        rwa [times_comm (M-N), times_minus, times_comm _ M, times_comm _ N] at r
  | join _ _ ih ik =>
    cases hg with
    | join v w =>
      obtain ⟨r, s⟩ := ih v
      obtain ⟨t, u⟩ := ik w
      have x := add_le_add_el r t
      have y := add_le_add_el s u
      rw [minus_sum, sum_width] at x y
      exact ⟨x, y⟩

private theorem abs_delta {x y : El F} (h : x-y ≤ η) (k : y-x ≤ η) : mag (x-y) ≤ η := by
  apply (mag_le _ _).mpr
  have t := neg_anti_el k
  rw [opp_diff] at t
  exact ⟨t, h⟩

theorem darboux_perturbation (hf : Darboux f p l u) (hg : Darboux g p i j)
    (sub : closedSegment a b ⊆ D) (h : ∀ x, mag (f x - g x) ≤ η) :
    mag (l-i) ≤ η*(b-a) ∧ mag (u-j) ≤ η*(b-a) ∧
    0 ≤ u-l ∧ u-l ≤ j-i + (η*(b-a) + η*(b-a)) := by
  obtain ⟨r, s⟩ := darboux_delta hf hg (fun x => le_trans (sides _).2 (h x))
  obtain ⟨t, v⟩ := darboux_delta hg hf (η := η) (fun x => by
    apply le_trans (sides _).2
    rw [dist_symm]
    exact h x)
  refine ⟨abs_delta r t, abs_delta s v, (sub_nonneg_iff _ _).mpr
    (hf.bracket.cross hf.bracket sub), ?_⟩
  have w := add_le_add_el (le_refl (j-i)) (add_le_add_el s t)
  rw [← plus_assoc, plus_comm (j-i), sub_chain, sub_chain] at w
  exact w

end

end TratadoAnalisis.Chapter23
