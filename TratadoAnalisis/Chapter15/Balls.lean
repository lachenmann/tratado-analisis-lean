import TratadoAnalisis.Chapter14.Geometric

/-! §15.1. Bolas de radio positivo y vecindades en el portador ordenado. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

/-- El radio forma parte del tipo. -/
abbrev Rad (F : OrderedFieldData.{u}) := {r : El F // 0 < r}

def unitRad (F : OrderedFieldData.{u}) : Rad F := ⟨1, pos_one F⟩
def ball (x : El F) (r : Rad F) : Set (El F) := {y | mag (y - x) < r.val}
def segment (x y : El F) : Set (El F) := {z | x < z ∧ z < y}
def closedSegment (x y : El F) : Set (El F) := {z | x ≤ z ∧ z ≤ y}
def leftHalf (x y : El F) : Set (El F) := {z | x ≤ z ∧ z < y}
def rightHalf (x y : El F) : Set (El F) := {z | x < z ∧ z ≤ y}

variable {r s : Rad F}

theorem mem_ball : y ∈ ball x r ↔ x - r.val < y ∧ y < x + r.val := error_lt _ _ _

theorem ball_segment (x : El F) (r : Rad F) :
    ball x r = segment (x - r.val) (x + r.val) := Set.ext fun _ => mem_ball

theorem center (x : El F) (r : Rad F) : x ∈ ball x r :=
  mem_ball.mpr ⟨sub_small _ r.property, lt_plus _ r.property⟩

theorem smaller_ball (h : s.val ≤ r.val) : ball x s ⊆ ball x r :=
  fun _ k => lt_of_lt_of_le k h

theorem dist_pos (h : y ≠ x) : 0 < mag (y - x) := by
  apply mag_strict
  intro e
  have a := minus_plus y x
  rw [e, zero_plus] at a
  exact h a.symm

theorem dist_symm (x y : El F) : mag (x - y) = mag (y - x) := by
  rw [← opp_diff y x, mag_neg]

theorem subball (h : y ∈ ball x r) :
    ball y ⟨r.val - mag (y - x), (sub_pos_iff _ _).mpr h⟩ ⊆ ball x r := by
  intro z hz
  have t := (translate_lt _ _ (mag (y-x))).mpr (show mag (z-y) < r.val - mag (y-x) from hz)
  rw [minus_plus] at t
  have k := mag_add (z-y) (y-x)
  rw [sub_chain] at k
  exact lt_of_le_of_lt k t

def Neighbor (A : Set (El F)) (x : El F) := ∃ r : Rad F, ball x r ⊆ A

theorem ball_neighbor (x : El F) (r : Rad F) : Neighbor (ball x r) x :=
  ⟨r, fun _ h => h⟩

theorem neighbor_mem (h : Neighbor A x) : x ∈ A := by
  obtain ⟨r, hr⟩ := h
  exact hr (center x r)

theorem neighbor_mono (h : A ⊆ B) (k : Neighbor A x) : Neighbor B x := by
  obtain ⟨r, hr⟩ := k
  exact ⟨r, fun _ a => h (hr a)⟩

theorem neighbor_inter (h : Neighbor A x) (k : Neighbor B x) : Neighbor (A ∩ B) x := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  rcases comparable r.val s.val with l | l
  · exact ⟨r, fun _ a => ⟨hr a, hs (smaller_ball l a)⟩⟩
  · exact ⟨s, fun _ a => ⟨hr (smaller_ball l a), hs a⟩⟩

theorem ball_left (x : El F) (r : Rad F) : ∃ y ∈ ball x r, y < x := by
  obtain ⟨y, l, h⟩ := between_el (sub_small x r.property)
  exact ⟨y, mem_ball.mpr ⟨l, lt_trans h (lt_plus x r.property)⟩, h⟩

theorem ball_right (x : El F) (r : Rad F) : ∃ y ∈ ball x r, x < y := by
  obtain ⟨y, l, h⟩ := between_el (lt_plus x r.property)
  exact ⟨y, mem_ball.mpr ⟨lt_trans (sub_small x r.property) l, h⟩, l⟩

end

end TratadoAnalisis.Chapter15
