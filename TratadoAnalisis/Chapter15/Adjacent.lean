import TratadoAnalisis.Chapter15.Intervals
import TratadoAnalisis.Chapter15.Operations

/-! §§15.7.2 y 15.7.4. Tres inclusiones estrictas con los mismos intervalos contiguos. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

theorem adjacent_union (l : x < y) (r : y < z) :
    closedSegment x y ∪ closedSegment y z = closedSegment x z := by
  apply Set.ext
  intro t
  constructor
  · rintro (a | b)
    · exact ⟨a.1, le_trans a.2 r.le⟩
    · exact ⟨le_trans l.le b.1, b.2⟩
  · intro a
    rcases comparable t y with h | h
    · exact Or.inl ⟨a.1, h⟩
    · exact Or.inr ⟨h, a.2⟩

theorem adjacent_inter (l : x < y) (r : y < z) :
    closedSegment x y ∩ closedSegment y z = {y} := by
  apply Set.ext
  intro t
  change (t ∈ closedSegment x y ∧ t ∈ closedSegment y z) ↔ t = y
  refine ⟨fun a => le_antisymm a.1.2 a.2.1, ?_⟩
  rintro rfl
  exact ⟨⟨l.le, le_rfl⟩, le_rfl, r.le⟩

theorem strict_interior_union (l : x < y) (r : y < z) :
    ProperSub (interior (closedSegment x y) ∪ interior (closedSegment y z))
      (interior (closedSegment x y ∪ closedSegment y z)) := by
  refine ⟨interior_union _ _, fun k => ?_⟩
  rw [adjacent_union l r, interior_closed_segment, interior_closed_segment,
    interior_closed_segment] at k
  rcases k (show y ∈ segment x z from ⟨l, r⟩) with h | h
  · exact lt_irrefl y h.2
  · exact lt_irrefl y h.1

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem strict_frontier_pair (l : x < y) (r : y < z) :
    ProperSub (frontier (closedSegment x y ∪ closedSegment y z))
      (frontier (closedSegment x y) ∪ frontier (closedSegment y z)) ∧
    ProperSub (frontier (closedSegment x y ∩ closedSegment y z))
      (frontier (closedSegment x y) ∪ frontier (closedSegment y z)) := by
  refine ⟨⟨frontier_union em _ _, fun k => ?_⟩, ⟨frontier_inter em _ _, fun k => ?_⟩⟩
  · rw [adjacent_union l r, frontier_closed_segment em (lt_trans l r),
      frontier_closed_segment em l, frontier_closed_segment em r] at k
    have t : y = x ∨ y = z := k (show y ∈ ({x, y} : Set (El F)) ∪ {y,z} from Or.inr (Or.inl rfl))
    exact ne_of_lt r (t.resolve_left (ne_of_gt l))
  · rw [adjacent_inter l r, frontier_single em, frontier_closed_segment em l,
      frontier_closed_segment em r] at k
    exact ne_of_lt l (k (show x ∈ ({x,y} : Set (El F)) ∪ {y,z} from Or.inl (Or.inl rfl)))

theorem strict_examples (F : OrderedFieldData.{u}) :
    ∃ A B : Set (El F),
      ProperSub (interior A ∪ interior B) (interior (A ∪ B)) ∧
      ProperSub (frontier (A ∪ B)) (frontier A ∪ frontier B) ∧
      ProperSub (frontier (A ∩ B)) (frontier A ∪ frontier B) := by
  obtain ⟨m, l, r⟩ := between_el (pos_one F)
  exact ⟨_, _, strict_interior_union l r, strict_frontier_pair em l r⟩

end

end TratadoAnalisis.Chapter15
