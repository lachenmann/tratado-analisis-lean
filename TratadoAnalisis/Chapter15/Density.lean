import TratadoAnalisis.Chapter15.Frontier

/-! §§15.9.1–5. Densidad por abiertos, por intervalos y por el interior del complemento. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

def DenseSet (A : Set (El F)) := closure A = Set.univ
def MeetsOpen (D : Set (El F)) :=
  ∀ U : Set (El F), OpenSet U → U.Nonempty → (U ∩ D).Nonempty
def MeetsIntervals (D : Set (El F)) :=
  ∀ x y : El F, x < y → (segment x y ∩ D).Nonempty

theorem dense_points : DenseSet D ↔ ∀ x, x ∈ closure D :=
  ⟨fun h x => (show closure D = Set.univ from h).symm ▸ (show x ∈ Set.univ from trivial),
    fun h => Set.ext fun x => ⟨fun _ => trivial, fun _ => h x⟩⟩

theorem dense_meets (h : DenseSet D) : MeetsOpen D := by
  rintro U k ⟨x, a⟩
  obtain ⟨r, hr⟩ := k x a
  obtain ⟨y, b, t⟩ := dense_points.mp h x r
  exact ⟨y, hr t, b⟩

theorem meets_segments (k : MeetsOpen D) : MeetsIntervals D := by
  intro x y h
  obtain ⟨z, p⟩ := between_el h
  exact k _ (open_segment x y) ⟨z, p⟩

theorem dense_intervals : DenseSet D ↔ MeetsIntervals D := by
  refine ⟨fun h => meets_segments (dense_meets h), fun h => dense_points.mpr ?_⟩
  intro x r
  obtain ⟨y, a, b⟩ := h (x-r.val) (x+r.val)
    (lt_trans (sub_small x r.property) (lt_plus x r.property))
  exact ⟨y, b, mem_ball.mpr a⟩

theorem dense_opens : DenseSet D ↔ MeetsOpen D :=
  ⟨dense_meets, fun h => dense_intervals.mpr (meets_segments h)⟩

theorem dense_superset (h : DenseSet D) (k : D ⊆ A) : DenseSet A :=
  dense_points.mpr fun x => closure_mono k (dense_points.mp h x)

theorem dense_open_inter (h : DenseSet D) (k : OpenSet A) :
    closure (A ∩ D) = closure A := by
  apply Set.Subset.antisymm (closure_mono fun _ a => a.1)
  intro x t r
  obtain ⟨y, a, b⟩ := t r
  obtain ⟨z, ⟨p, q⟩, c⟩ := dense_meets h _ (open_inter k (open_ball x r)) ⟨y, a, b⟩
  exact ⟨z, ⟨p, c⟩, q⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem dense_complement : DenseSet A ↔ interior Aᶜ = ∅ := by
  constructor
  · intro h
    exact empty_by fun x a => closure_not_exterior (dense_points.mp h x) a
  · intro h
    apply dense_points.mpr
    intro x
    rw [closure_iff em, exterior_interior, h]
    exact fun a => a

theorem dense_frontier (h : DenseSet A) : frontier A = (interior A)ᶜ := by
  rw [frontier_diff em, show closure A = Set.univ from h]
  exact Set.ext fun _ => ⟨fun a => a.2, fun a => ⟨trivial, a⟩⟩

theorem dense_pair (h : DenseSet A) (k : DenseSet Aᶜ) :
    interior A = ∅ ∧ interior Aᶜ = ∅ ∧ frontier A = Set.univ ∧ frontier Aᶜ = Set.univ := by
  have i := (dense_complement em).mp k
  rw [twice_compl em] at i
  have f : frontier A = Set.univ := by
    rw [dense_frontier em h, i]
    exact Set.ext fun _ => ⟨fun _ => trivial, fun _ a => a⟩
  exact ⟨i, (dense_complement em).mp h, f, (frontier_complement em A).trans f⟩

end

end TratadoAnalisis.Chapter15
