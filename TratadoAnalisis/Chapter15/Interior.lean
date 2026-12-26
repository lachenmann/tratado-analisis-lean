import TratadoAnalisis.Chapter15.Balls

/-! §15.2. Interior, abiertos, operaciones con familias y semirrectas de §15.3. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

universe v

/-- Intersecciones relativas al portador, incluso para el índice vacío. -/
def unionOf {ι : Type v} (f : ι → Set (El F)) : Set (El F) := {x | ∃ i, x ∈ f i}
def interOf {ι : Type v} (f : ι → Set (El F)) : Set (El F) := {x | ∀ i, x ∈ f i}

def interior (A : Set (El F)) : Set (El F) := {x | Neighbor A x}
def OpenSet (A : Set (El F)) := ∀ x ∈ A, Neighbor A x

theorem interior_iff : x ∈ interior A ↔ Neighbor A x := Iff.rfl
theorem interior_sub : interior A ⊆ A := fun _ h => neighbor_mem h
theorem interior_mono (h : A ⊆ B) : interior A ⊆ interior B :=
  fun _ a => neighbor_mono h a

theorem open_ball (x : El F) (r : Rad F) : OpenSet (ball x r) :=
  fun _ h => ⟨_, subball h⟩

theorem open_iff : OpenSet A ↔ interior A = A := by
  refine ⟨fun h => Set.Subset.antisymm interior_sub (fun x a => h x a), ?_⟩
  intro h x a
  exact interior_iff.mp (h.symm ▸ a : x ∈ interior A)

theorem open_empty (F : OrderedFieldData.{u}) : OpenSet (∅ : Set (El F)) :=
  fun _ h => False.elim h

theorem open_all (F : OrderedFieldData.{u}) : OpenSet (Set.univ : Set (El F)) :=
  fun _ _ => ⟨unitRad F, fun _ _ => trivial⟩

theorem open_unionOf {ι : Type v} {f : ι → Set (El F)} (h : ∀ i, OpenSet (f i)) :
    OpenSet (unionOf f) := by
  rintro x ⟨i, a⟩
  exact neighbor_mono (fun _ k => ⟨i, k⟩) (h i x a)

theorem open_union (h : OpenSet A) (k : OpenSet B) : OpenSet (A ∪ B) := by
  rintro x (a | b)
  · exact neighbor_mono (fun _ t => Or.inl t) (h x a)
  · exact neighbor_mono (fun _ t => Or.inr t) (k x b)

theorem open_inter (h : OpenSet A) (k : OpenSet B) : OpenSet (A ∩ B) :=
  fun x a => neighbor_inter (h x a.1) (k x a.2)

def finiteInter : List (Set (El F)) → Set (El F)
  | [] => Set.univ
  | a :: l => a ∩ finiteInter l

theorem open_finiteInter (l : List (Set (El F))) (h : ∀ i ∈ l, OpenSet i) :
    OpenSet (finiteInter l) := by
  induction l with
  | nil => exact open_all F
  | cons a l ih =>
    exact open_inter (h a List.mem_cons_self) (ih fun i k => h i (List.mem_cons_of_mem _ k))

theorem open_interior (A : Set (El F)) : OpenSet (interior A) := by
  rintro x ⟨r, hr⟩
  exact ⟨r, fun y a => neighbor_mono hr (open_ball x r y a)⟩

theorem greatest_open (h : OpenSet B) (k : B ⊆ A) : B ⊆ interior A :=
  fun x b => neighbor_mono k (h x b)

def below (y : El F) : Set (El F) := {x | x < y}
def above (x : El F) : Set (El F) := {y | x < y}

theorem open_below (y : El F) : OpenSet (below y) := by
  intro x h
  refine ⟨⟨y - x, (sub_pos_iff _ _).mpr h⟩, ?_⟩
  intro z hz
  have t : z < x + (y - x) := (mem_ball.mp hz).2
  rwa [plus_comm, minus_plus] at t

theorem open_above (x : El F) : OpenSet (above x) := by
  intro y h
  refine ⟨⟨y - x, (sub_pos_iff _ _).mpr h⟩, ?_⟩
  intro z hz
  have t : y - (y - x) < z := (mem_ball.mp hz).1
  change y + -(y - x) < z at t
  rwa [opp_diff, plus_comm, minus_plus] at t

theorem open_segment (x y : El F) : OpenSet (segment x y) :=
  open_inter (open_above x) (open_below y)

theorem not_open_single (x : El F) : ¬ OpenSet ({x} : Set (El F)) := by
  intro h
  obtain ⟨r, hr⟩ := h x rfl
  obtain ⟨y, hy, k⟩ := ball_left x r
  exact (ne_of_lt k) (hr hy)

theorem interior_single (x : El F) : interior {x} = ∅ := by
  apply Set.ext
  intro y
  refine ⟨fun h => ?_, fun h => False.elim h⟩
  have e : y = x := Set.mem_singleton_iff.mp (interior_sub h)
  subst y
  exact not_open_single x (by rintro z (rfl : z = x); exact h)

end

end TratadoAnalisis.Chapter15
