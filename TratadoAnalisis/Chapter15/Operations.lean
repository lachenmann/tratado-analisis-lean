import TratadoAnalisis.Chapter15.Frontier

/-! §15.7. Leyes del interior y de la frontera. Familias vacías y contraejemplos. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

universe v

theorem interior_empty (F : OrderedFieldData.{u}) : interior (∅ : Set (El F)) = ∅ :=
  open_iff.mp (open_empty F)
theorem interior_all (F : OrderedFieldData.{u}) : interior (Set.univ : Set (El F)) = Set.univ :=
  open_iff.mp (open_all F)
theorem interior_twice (A : Set (El F)) : interior (interior A) = interior A :=
  open_iff.mp (open_interior A)

theorem interior_inter (A B : Set (El F)) : interior (A ∩ B) = interior A ∩ interior B :=
  Set.ext fun _ => ⟨fun h => ⟨neighbor_mono (A := A ∩ B) (fun _ a => a.1) h,
    neighbor_mono (A := A ∩ B) (fun _ a => a.2) h⟩, fun h => neighbor_inter h.1 h.2⟩

theorem interior_finite (l : List (Set (El F))) :
    interior (finiteInter l) = finiteInter (l.map interior) := by
  induction l with
  | nil => exact interior_all F
  | cons a l ih => rw [finiteInter, interior_inter, ih, List.map_cons, finiteInter]

theorem interior_union (A B : Set (El F)) : interior A ∪ interior B ⊆ interior (A ∪ B) := by
  rintro x (a | b)
  · exact interior_mono (A := A) (fun _ h => Or.inl h) a
  · exact interior_mono (A := B) (fun _ h => Or.inr h) b

theorem interior_unionOf {ι : Type v} (f : ι → Set (El F)) :
    unionOf (fun i => interior (f i)) ⊆ interior (unionOf f) := by
  rintro x ⟨i, h⟩
  exact interior_mono (A := f i) (B := unionOf f) (fun _ a => ⟨i, a⟩) h

theorem interior_interOf {ι : Type v} (f : ι → Set (El F)) :
    interior (interOf f) ⊆ interOf (fun i => interior (f i)) :=
  fun _ h i => interior_mono (A := interOf f) (fun _ a => a i) h

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem strict_interior_interOf (x : El F) :
    ProperSub (interior (interOf (ball x))) (interOf (fun r => interior (ball x r))) := by
  refine ⟨interior_interOf (ball x), fun k => ?_⟩
  have a : x ∈ interOf (fun r => interior (ball x r)) :=
    fun r => open_ball x r x (center x r)
  have h := k a
  rw [all_balls em, interior_single] at h
  exact h

theorem frontier_union (A B : Set (El F)) : frontier (A ∪ B) ⊆ frontier A ∪ frontier B := by
  rw [frontier_diff em, closure_union em, frontier_diff em, frontier_diff em]
  intro x h
  rcases h.1 with a | b
  · exact Or.inl ⟨a, fun t => h.2 (interior_union A B (Or.inl t))⟩
  · exact Or.inr ⟨b, fun t => h.2 (interior_union A B (Or.inr t))⟩

theorem frontier_inter (A B : Set (El F)) : frontier (A ∩ B) ⊆ frontier A ∪ frontier B := by
  rw [frontier_diff em, interior_inter, frontier_diff em, frontier_diff em]
  intro x h
  have k := closure_inter A B h.1
  rcases em (x ∈ interior A) with a | a
  · exact Or.inr ⟨k.2, fun b => h.2 ⟨a, b⟩⟩
  · exact Or.inl ⟨k.1, a⟩

theorem frontier_difference (A B : Set (El F)) :
    frontier (A \ B) ⊆ frontier A ∪ frontier B := by
  have h := frontier_inter em A Bᶜ
  rw [frontier_complement em] at h
  exact h

theorem frontier_interior (A : Set (El F)) : frontier (interior A) ⊆ frontier A := by
  rw [frontier_diff em, interior_twice, frontier_diff em]
  exact fun _ h => ⟨closure_mono interior_sub h.1, h.2⟩

theorem frontier_closure (A : Set (El F)) : frontier (closure A) ⊆ frontier A := by
  rw [frontier_diff em, closure_twice em, frontier_diff em]
  exact fun _ h => ⟨h.1, fun a => h.2 (interior_mono sub_closure a)⟩

theorem closure_punctured (x : El F) : closure ({x} : Set (El F))ᶜ = Set.univ := by
  rw [closure_complement em, interior_single]
  exact Set.ext fun _ => ⟨fun _ => trivial, fun _ h => h⟩

theorem strict_frontier_interior (x : El F) :
    ProperSub (frontier (interior {x})) (frontier {x}) := by
  rw [interior_single, frontier_empty em, frontier_single em]
  exact ⟨fun _ a => False.elim a, fun h => h (show x ∈ ({x} : Set (El F)) from rfl)⟩

theorem strict_frontier_closure (x : El F) :
    ProperSub (frontier (closure ({x} : Set (El F))ᶜ)) (frontier ({x} : Set (El F))ᶜ) := by
  rw [closure_punctured em, frontier_all em, frontier_complement em, frontier_single em]
  exact ⟨fun _ a => False.elim a, fun h => h (show x ∈ ({x} : Set (El F)) from rfl)⟩

end

end TratadoAnalisis.Chapter15
