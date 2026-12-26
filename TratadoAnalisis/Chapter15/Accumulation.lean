import TratadoAnalisis.Chapter15.Closure

/-! §15.5. Acumulación, aislamiento, descomposición y cerradura del derivado. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

universe v

def derived (A : Set (El F)) : Set (El F) := {x | x ∈ closure (A \ {x})}

theorem acc_iff : x ∈ derived A ↔ ∀ r : Rad F, ∃ y ∈ A, y ≠ x ∧ y ∈ ball x r := by
  constructor
  · intro h r
    obtain ⟨y, ⟨a, k⟩, t⟩ := h r
    exact ⟨y, a, k, t⟩
  · intro h r
    obtain ⟨y, a, k, t⟩ := h r
    exact ⟨y, ⟨a, k⟩, t⟩

theorem acc_distance :
    x ∈ derived A ↔ ∀ r : Rad F, ∃ y ∈ A, 0 < mag (y-x) ∧ mag (y-x) < r.val := by
  rw [acc_iff]
  constructor
  · intro h r
    obtain ⟨y, a, k, t⟩ := h r
    exact ⟨y, a, dist_pos k, t⟩
  · intro h r
    obtain ⟨y, a, k, t⟩ := h r
    refine ⟨y, a, ?_, t⟩
    rintro rfl
    rw [sub_same, mag_zero] at k
    exact lt_irrefl _ k

theorem derived_sub : derived A ⊆ closure A :=
  fun x h => closure_mono (A := A \ {x}) (fun _ k => k.1) h

theorem derived_mono (h : A ⊆ B) : derived A ⊆ derived B :=
  fun x k => closure_mono (A := A \ {x}) (B := B \ {x}) (fun _ a => ⟨h a.1, a.2⟩) k

theorem derived_unionOf {ι : Type v} (f : ι → Set (El F)) :
    unionOf (fun i => derived (f i)) ⊆ derived (unionOf f) := by
  rintro x ⟨i, h⟩
  exact derived_mono (A := f i) (B := unionOf f) (fun _ a => ⟨i, a⟩) h

def Isolated (A : Set (El F)) (x : El F) := x ∈ A ∧ ∃ r : Rad F, ball x r ∩ A = {x}

theorem open_acc (h : OpenSet A) : A ⊆ derived A := by
  intro x a
  apply acc_iff.mpr
  intro r
  obtain ⟨s, hs⟩ := neighbor_inter (h x a) (ball_neighbor x r)
  obtain ⟨y, b, l⟩ := ball_left x s
  exact ⟨y, (hs b).1, ne_of_lt l, (hs b).2⟩

theorem derived_empty (F : OrderedFieldData.{u}) : derived (∅ : Set (El F)) = ∅ := by
  apply empty_by
  intro x h
  obtain ⟨_, a, _⟩ := h (unitRad F)
  exact a.1

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem closure_decomposition (A : Set (El F)) : closure A = A ∪ derived A := by
  apply Set.ext
  intro x
  refine ⟨fun h => ?_, fun h => Or.elim h (fun k => sub_closure k) (fun k => derived_sub k)⟩
  rcases em (x ∈ A) with a | a
  · exact Or.inl a
  right
  exact closure_mono (A := A) (B := A \ {x}) (fun _ k => ⟨k, fun e => a (e ▸ k)⟩) h

theorem closed_iff_derived : ClosedSet A ↔ derived A ⊆ A := by
  rw [closed_iff em, closure_decomposition em]
  exact ⟨fun h _ k => h ▸ (show _ ∈ A ∪ derived A from Or.inr k),
    fun h => Set.ext fun _ => ⟨fun a => Or.elim a id (fun k => h k), Or.inl⟩⟩

theorem isolated_iff : Isolated A x ↔ x ∈ A ∧ x ∉ derived A := by
  constructor
  · rintro ⟨a, r, h⟩
    refine ⟨a, fun k => ?_⟩
    obtain ⟨y, ⟨b, t⟩, l⟩ := k r
    exact t (h ▸ (show y ∈ ball x r ∩ A from ⟨l, b⟩))
  · rintro ⟨a, h⟩
    have k : x ∈ (closure (A \ {x}))ᶜ := h
    rw [compl_closure em] at k
    obtain ⟨r, hr⟩ := k
    refine ⟨a, r, Set.ext fun y => ⟨fun b => recover_prop em fun t => hr b.1 ⟨b.2, t⟩, ?_⟩⟩
    rintro (rfl : y = x)
    exact ⟨center _ _, a⟩

theorem isolated_set (A : Set (El F)) : {x | Isolated A x} = A \ derived A :=
  Set.ext fun _ => isolated_iff em

theorem closed_derived (A : Set (El F)) : ClosedSet (derived A) := by
  intro x h
  have k : x ∈ (closure (A \ {x}))ᶜ := h
  have o := closed_closure em (A \ {x})
  apply neighbor_mono _ (o x k)
  intro y t p
  rcases em (y = x) with e | e
  · exact h (e ▸ p)
  obtain ⟨r, hr⟩ := neighbor_inter (o y t) (closed_single em x y e)
  obtain ⟨z, a, b⟩ := derived_sub p r
  exact (hr b).1 (sub_closure ⟨a, (hr b).2⟩)

theorem derived_open (h : OpenSet A) : derived A = closure A :=
  Set.Subset.antisymm derived_sub (least_closed em (closed_derived em A) (open_acc h))

theorem derived_union (A B : Set (El F)) : derived (A ∪ B) = derived A ∪ derived B := by
  apply Set.ext
  intro x
  change x ∈ closure ((A ∪ B) \ {x}) ↔ x ∈ closure (A \ {x}) ∪ closure (B \ {x})
  rw [← closure_union em]
  have e : (A ∪ B) \ {x} = (A \ {x}) ∪ (B \ {x}) := by
    apply Set.ext
    intro y
    exact ⟨fun h => Or.elim h.1 (fun a => Or.inl ⟨a, h.2⟩) (fun b => Or.inr ⟨b, h.2⟩),
      fun h => Or.elim h (fun a => ⟨Or.inl a.1, a.2⟩) (fun b => ⟨Or.inr b.1, b.2⟩)⟩
  rw [e]

theorem derived_single (x : El F) : derived {x} = ∅ := by
  apply empty_by
  intro y h
  have k := derived_sub h
  rw [closure_single em] at k
  change y = x at k
  subst y
  obtain ⟨z, a, t, _⟩ := acc_iff.mp h (unitRad F)
  exact t a

end

end TratadoAnalisis.Chapter15
