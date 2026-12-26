import TratadoAnalisis.Chapter15.Frontier

/-! §§15.3.10, 15.5.9, 15.6.8 y 15.9.8. Intervalos y familias de singletons. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

theorem segment_sub : segment x y ⊆ closedSegment x y := fun _ a => ⟨a.1.le, a.2.le⟩

theorem endpoints (h : x < y) : x ∈ closure (segment x y) ∧ y ∈ closure (segment x y) := by
  constructor
  · intro r
    obtain ⟨s, k⟩ := neighbor_inter (open_below y x h) (ball_neighbor x r)
    obtain ⟨z, b, l⟩ := ball_right x s
    exact ⟨z, ⟨l, (k b).1⟩, (k b).2⟩
  · intro r
    obtain ⟨s, k⟩ := neighbor_inter (open_above x y h) (ball_neighbor y r)
    obtain ⟨z, b, l⟩ := ball_left y s
    exact ⟨z, ⟨(k b).1, l⟩, (k b).2⟩

theorem interior_closed_segment (x y : El F) : interior (closedSegment x y) = segment x y := by
  refine Set.Subset.antisymm ?_ (greatest_open (open_segment _ _) segment_sub)
  intro z a
  obtain ⟨r, hr⟩ := a
  obtain ⟨l, hl, p⟩ := ball_left z r
  obtain ⟨u, hu, q⟩ := ball_right z r
  exact ⟨lt_of_le_of_lt (hr hl).1 p, lt_of_lt_of_le q (hr hu).2⟩

theorem not_open_left (h : x < y) : ¬ OpenSet (leftHalf x y) := by
  intro k
  obtain ⟨r, hr⟩ := k x ⟨le_rfl, h⟩
  obtain ⟨z, a, l⟩ := ball_left x r
  exact not_lt_of_ge (hr a).1 l

theorem not_closed_left (h : x < y) : ¬ ClosedSet (leftHalf x y) := by
  intro k
  obtain ⟨r, hr⟩ := k y (fun t => lt_irrefl y t.2)
  obtain ⟨z, a, b⟩ := (endpoints h).2 r
  exact hr b ⟨a.1.le, a.2⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem segment_cases (h : z ∈ closedSegment x y) : z = x ∨ z = y ∨ z ∈ segment x y := by
  rcases split_lt em x z with l | l
  · rcases split_lt em z y with k | k
    · exact Or.inr (Or.inr ⟨l, k⟩)
    · exact Or.inr (Or.inl (le_antisymm h.2 k))
  · exact Or.inl (le_antisymm l h.1)

theorem closure_segment (h : x < y) : closure (segment x y) = closedSegment x y := by
  refine Set.Subset.antisymm (least_closed em (closed_segment em _ _) segment_sub) ?_
  intro z k
  rcases segment_cases em k with rfl | rfl | t
  · exact (endpoints h).1
  · exact (endpoints h).2
  · exact sub_closure t

theorem derived_segment (h : x < y) : derived (segment x y) = closedSegment x y :=
  (derived_open em (open_segment _ _)).trans (closure_segment em h)

theorem strict_derived_unionOf (h : x < y) :
    let f := fun t : {t // t ∈ segment x y} => ({t.val} : Set (El F))
    ProperSub (unionOf (fun t => derived (f t))) (derived (unionOf f)) := by
  intro f
  have e : unionOf f = segment x y := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨t, (a : z = t.val)⟩
      exact a.symm ▸ t.property
    · exact fun a => ⟨⟨z, a⟩, rfl⟩
  refine ⟨derived_unionOf f, fun k => ?_⟩
  have a : x ∈ derived (unionOf f) := by
    rw [e, derived_segment em h]
    exact ⟨le_rfl, h.le⟩
  obtain ⟨t, ht⟩ := k a
  change x ∈ derived {t.val} at ht
  rw [derived_single em] at ht
  exact ht

/-- El mismo cálculo cubre los cuatro posibles convenios sobre extremos. -/
theorem segment_sandwich (h : x < y) (l : segment x y ⊆ A) (k : A ⊆ closedSegment x y) :
    interior A = segment x y ∧ closure A = closedSegment x y ∧ frontier A = {x, y} := by
  have i := interior_mono k
  rw [interior_closed_segment] at i
  have u := Set.Subset.antisymm i (greatest_open (open_segment x y) l)
  have c := closure_mono l
  rw [closure_segment em h] at c
  have v := Set.Subset.antisymm (least_closed em (closed_segment em _ _) k) c
  refine ⟨u, v, ?_⟩
  rw [frontier_diff em, u, v]
  apply Set.ext
  intro z
  change (z ∈ closedSegment x y ∧ z ∉ segment x y) ↔ z = x ∨ z = y
  constructor
  · intro a
    exact (segment_cases em a.1).imp_right (fun t => t.resolve_right a.2)
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, h.le⟩, fun a => lt_irrefl _ a.1⟩
    · exact ⟨⟨h.le, le_rfl⟩, fun a => lt_irrefl _ a.2⟩

theorem frontier_segment (h : x < y) : frontier (segment x y) = {x, y} :=
  (segment_sandwich em h (fun _ a => a) segment_sub).2.2

theorem frontier_closed_segment (h : x < y) : frontier (closedSegment x y) = {x, y} :=
  (segment_sandwich em h segment_sub (fun _ a => a)).2.2

theorem left_interval (h : x < y) : interior (leftHalf x y) = segment x y ∧
    closure (leftHalf x y) = closedSegment x y ∧ frontier (leftHalf x y) = {x, y} :=
  segment_sandwich em h (fun _ a => ⟨a.1.le, a.2⟩) (fun _ a => ⟨a.1, a.2.le⟩)

theorem right_interval (h : x < y) : interior (rightHalf x y) = segment x y ∧
    closure (rightHalf x y) = closedSegment x y ∧ frontier (rightHalf x y) = {x, y} :=
  segment_sandwich em h (fun _ a => ⟨a.1, a.2.le⟩) (fun _ a => ⟨a.1.le, a.2⟩)

end

end TratadoAnalisis.Chapter15
