import TratadoAnalisis.Chapter15.Accumulation

/-! §15.6. Frontera, partición disjunta de la recta y criterios de apertura y cerradura. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

def frontier (A : Set (El F)) := closure A ∩ closure Aᶜ

theorem frontier_iff : x ∈ frontier A ↔ ∀ r : Rad F,
    (∃ y ∈ A, y ∈ ball x r) ∧ (∃ y ∉ A, y ∈ ball x r) :=
  ⟨fun h r => ⟨h.1 r, h.2 r⟩, fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩⟩

theorem frontier_closures (A : Set (El F)) : frontier A = closure A ∩ closure Aᶜ := rfl

theorem frontier_not_interior (h : x ∈ frontier A) : x ∉ interior A := by
  rintro ⟨r, hr⟩
  obtain ⟨y, a, b⟩ := h.2 r
  exact a (hr b)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem closure_complement (A : Set (El F)) : closure Aᶜ = (interior A)ᶜ := by
  rw [closure_compl_exterior em, exterior_interior, twice_compl em]

theorem frontier_diff (A : Set (El F)) : frontier A = closure A \ interior A := by
  rw [frontier_closures, closure_complement em]
  rfl

theorem closure_parts (A : Set (El F)) : closure A = interior A ∪ frontier A := by
  rw [frontier_diff em]
  apply Set.ext
  intro x
  constructor
  · intro h
    exact (em (x ∈ interior A)).imp_right fun t => ⟨h, t⟩
  · exact fun h => Or.elim h (fun a => sub_closure (interior_sub a)) (fun a => a.1)

theorem partition_line (A : Set (El F)) :
    Set.univ = interior A ∪ frontier A ∪ exterior A ∧
    interior A ∩ frontier A = ∅ ∧ frontier A ∩ exterior A = ∅ ∧ exterior A ∩ interior A = ∅ := by
  refine ⟨?_, disjoint_iff.mpr (fun _ a k => frontier_not_interior k a),
    disjoint_iff.mpr (fun _ k => closure_not_exterior k.1), exterior_separated A⟩
  rw [← closure_parts em, ← compl_closure em]
  exact Set.ext fun x => ⟨fun _ => em (x ∈ closure A), fun _ => trivial⟩

theorem closed_frontier (A : Set (El F)) : ClosedSet (frontier A) :=
  closed_inter em (closed_closure em A) (closed_closure em Aᶜ)

theorem frontier_complement (A : Set (El F)) : frontier Aᶜ = frontier A := by
  unfold frontier
  rw [twice_compl em]
  exact Set.ext fun _ => and_comm

theorem open_iff_frontier : OpenSet A ↔ A ∩ frontier A = ∅ := by
  rw [disjoint_iff]
  refine ⟨fun h x a b => frontier_not_interior b (h x a), fun h x a => ?_⟩
  apply recover_prop em
  intro k
  apply h x a
  rw [frontier_diff em]
  exact ⟨sub_closure a, k⟩

theorem closed_iff_frontier : ClosedSet A ↔ frontier A ⊆ A := by
  constructor
  · exact fun h _ t => least_closed em h (fun _ a => a) t.1
  · intro h
    apply (closed_iff em).mpr
    refine Set.Subset.antisymm ?_ sub_closure
    rw [closure_parts em]
    exact fun _ k => Or.elim k (fun a => interior_sub a) (fun a => h a)

theorem frontier_empty_iff : frontier A = ∅ ↔ OpenSet A ∧ ClosedSet A := by
  rw [open_iff_frontier em, closed_iff_frontier em, disjoint_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨fun _ _ k => k, fun _ k => False.elim k⟩
  · exact fun h => empty_by fun x a => h.1 x (h.2 a) a

theorem frontier_empty (F : OrderedFieldData.{u}) : frontier (∅ : Set (El F)) = ∅ :=
  (frontier_empty_iff em).mpr ⟨open_empty F, closed_empty F⟩
theorem frontier_all (F : OrderedFieldData.{u}) : frontier (Set.univ : Set (El F)) = ∅ :=
  (frontier_empty_iff em).mpr ⟨open_all F, closed_all F⟩

theorem frontier_single (x : El F) : frontier {x} = {x} := by
  rw [frontier_diff em, closure_single em, interior_single]
  exact Set.ext fun _ => ⟨fun a => a.1, fun a => ⟨a, fun b => b⟩⟩

theorem frontier_not_mono (x : El F) :
    ({x} : Set (El F)) ⊆ Set.univ ∧ ¬ frontier {x} ⊆ frontier Set.univ := by
  rw [frontier_single em, frontier_all em]
  exact ⟨fun _ _ => trivial, fun h => h (show x ∈ ({x} : Set (El F)) from rfl)⟩

end

end TratadoAnalisis.Chapter15
