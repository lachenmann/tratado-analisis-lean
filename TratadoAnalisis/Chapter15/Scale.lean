import TratadoAnalisis.Chapter15.Frontier

/-! §§15.8.1–2. Una escala cofinal para las cinco pruebas de proximidad. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

def eta (F : OrderedFieldData.{u}) (n : Nat) : Rad F :=
  ⟨radius F n, radius_pos F n⟩

theorem squeezed_sequence {a : RealSeq F} (h : ∀ n, a n ∈ ball x (eta F n))
    (k : radius F ⟶ᵣ 0) : a ⟶ᵣ x := by
  intro ε e
  obtain ⟨N, t⟩ := k ε e
  refine ⟨N, fun n hn => lt_trans (show mag (a n - x) < radius F n from h n) ?_⟩
  have v : mag (radius F n - 0) < ε := t n hn
  rw [minus_zero, mag_of_nonneg (radius_pos F n).le] at v
  exact v

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem cofinal_radii (r : Rad F) :
    ∃ N, ∀ n ≥ N, 0 < radius F n ∧ radius F n < r.val := by
  obtain ⟨N, t⟩ := radius_zero em C r.val r.property
  refine ⟨N, fun n h => ⟨radius_pos _ _, ?_⟩⟩
  have k : mag (radius F n - 0) < r.val := t n h
  rwa [minus_zero, mag_of_nonneg (radius_pos F n).le] at k

theorem scale_ball (x : El F) (r : Rad F) : ∃ n, ball x (eta F n) ⊆ ball x r := by
  obtain ⟨n, k⟩ := cofinal_radii em C r
  exact ⟨n, smaller_ball (k n le_rfl).2.le⟩

theorem closure_scale :
    x ∈ closure A ↔ ∀ n, ∃ y ∈ A, mag (y-x) < radius F n := by
  refine ⟨fun h n => h (eta F n), fun h r => ?_⟩
  obtain ⟨n, k⟩ := scale_ball em C x r
  obtain ⟨y, a, b⟩ := h n
  exact ⟨y, a, k b⟩

theorem derived_scale :
    x ∈ derived A ↔ ∀ n, ∃ y ∈ A, y ≠ x ∧ mag (y-x) < radius F n := by
  rw [acc_iff]
  refine ⟨fun h n => h (eta F n), fun h r => ?_⟩
  obtain ⟨n, k⟩ := scale_ball em C x r
  obtain ⟨y, a, t, b⟩ := h n
  exact ⟨y, a, t, k b⟩

theorem frontier_scale : x ∈ frontier A ↔
    (∀ n, ∃ y ∈ A, mag (y-x) < radius F n) ∧ (∀ n, ∃ y ∉ A, mag (y-x) < radius F n) :=
  and_congr (closure_scale em C) (closure_scale em C (A := Aᶜ))

theorem interior_scale : x ∈ interior A ↔ ∃ n, ball x (eta F n) ⊆ A := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨n, k⟩ := scale_ball em C x r
    exact ⟨n, fun _ t => h (k t)⟩
  · rintro ⟨n, h⟩
    exact ⟨eta F n, h⟩

theorem exterior_scale : x ∈ exterior A ↔ ∃ n, ball x (eta F n) ∩ A = ∅ := by
  rw [exterior_interior, interior_scale em C]
  exact exists_congr fun _ => ⟨fun h => disjoint_iff.mpr fun _ a => h a,
    fun h y => disjoint_iff.mp h y⟩

end

end TratadoAnalisis.Chapter15
