import TratadoAnalisis.Chapter15.Closed

/-! §15.4. Adherencia, menor cerrado y comportamiento con familias de conjuntos. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

universe v

/-- Inclusión propia expresada directamente para evitar depender de
la estructura de álgebra booleana atómica completa de Mathlib. -/
def ProperSub (A B : Set (El F)) := A ⊆ B ∧ ¬ B ⊆ A

def Adherent (A : Set (El F)) (x : El F) := ∀ r : Rad F, ∃ y ∈ A, y ∈ ball x r
def closure (A : Set (El F)) : Set (El F) := {x | Adherent A x}

theorem sub_closure : A ⊆ closure A := fun x h r => ⟨x, h, center x r⟩
theorem closure_mono (h : A ⊆ B) : closure A ⊆ closure B := by
  intro x t r
  obtain ⟨y, hy, b⟩ := t r
  exact ⟨y, h hy, b⟩

theorem closure_inter (A B : Set (El F)) : closure (A ∩ B) ⊆ closure A ∩ closure B :=
  fun _ h => ⟨closure_mono (fun _ a => a.1) h, closure_mono (fun _ a => a.2) h⟩

theorem closure_unionOf {ι : Type v} (f : ι → Set (El F)) :
    unionOf (fun i => closure (f i)) ⊆ closure (unionOf f) := by
  rintro x ⟨i, h⟩
  exact closure_mono (A := f i) (B := unionOf f) (fun _ a => ⟨i, a⟩) h

theorem closure_interOf {ι : Type v} (f : ι → Set (El F)) :
    closure (interOf f) ⊆ interOf (fun i => closure (f i)) :=
  fun _ h i => closure_mono (A := interOf f) (fun _ a => a i) h

theorem closure_not_exterior (h : x ∈ closure A) : x ∉ exterior A := by
  rintro ⟨r, hr⟩
  obtain ⟨y, a, b⟩ := h r
  exact hr b a

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem closure_iff : x ∈ closure A ↔ x ∉ exterior A := by
  refine ⟨closure_not_exterior, fun h r => recover_prop em fun k => ?_⟩
  exact h ⟨r, fun y a b => k ⟨y, b, a⟩⟩

theorem closure_compl_exterior (A : Set (El F)) : closure A = (exterior A)ᶜ :=
  Set.ext fun _ => closure_iff em

theorem compl_closure (A : Set (El F)) : (closure A)ᶜ = exterior A := by
  rw [closure_compl_exterior em, twice_compl em]

theorem closed_closure (A : Set (El F)) : ClosedSet (closure A) := by
  unfold ClosedSet
  rw [compl_closure em]
  exact open_exterior _

theorem least_closed (h : ClosedSet B) (k : A ⊆ B) : closure A ⊆ B :=
  fun x t => recover_prop em fun a => closure_not_exterior (closure_mono k t) (h x a)

theorem closed_hull (A : Set (El F)) :
    Nonempty {B : Set (El F) // A ⊆ B ∧ ClosedSet B} ∧
    closure A = interOf (fun B : {B : Set (El F) // A ⊆ B ∧ ClosedSet B} => B.val) := by
  have c : A ⊆ closure A ∧ ClosedSet (closure A) := ⟨sub_closure, closed_closure em A⟩
  exact ⟨⟨⟨_, c⟩⟩, Set.ext fun _ => ⟨fun h b => least_closed em b.property.2 b.property.1 h,
    fun h => h ⟨_, c⟩⟩⟩

theorem closed_iff : ClosedSet A ↔ closure A = A := by
  refine ⟨fun h => Set.Subset.antisymm (least_closed em h (fun _ t => t)) sub_closure, ?_⟩
  intro h
  rw [← h]
  exact closed_closure em _

theorem closure_twice (A : Set (El F)) : closure (closure A) = closure A :=
  (closed_iff em).mp (closed_closure em _)

theorem closure_empty (F : OrderedFieldData.{u}) : closure (∅ : Set (El F)) = ∅ :=
  (closed_iff em).mp (closed_empty F)
theorem closure_all (F : OrderedFieldData.{u}) : closure (Set.univ : Set (El F)) = Set.univ :=
  (closed_iff em).mp (closed_all F)
theorem closure_single (x : El F) : closure {x} = {x} :=
  (closed_iff em).mp (closed_single em x)

theorem closure_union (A B : Set (El F)) : closure (A ∪ B) = closure A ∪ closure B := by
  apply Set.Subset.antisymm
  · apply least_closed em (closed_union (closed_closure em A) (closed_closure em B))
    rintro x (h | h)
    · exact Or.inl (sub_closure h)
    · exact Or.inr (sub_closure h)
  · rintro x (h | h)
    · exact closure_mono (A := A) (fun _ a => Or.inl a) h
    · exact closure_mono (A := B) (fun _ a => Or.inr a) h

theorem strict_closure_inter (x : El F) :
    ProperSub (closure (below x ∩ above x)) (closure (below x) ∩ closure (above x)) := by
  refine ⟨closure_inter _ _, fun h => ?_⟩
  have l : x ∈ closure (below x) := by
    intro r
    obtain ⟨y, hy, t⟩ := ball_left x r
    exact ⟨y, t, hy⟩
  have k : x ∈ closure (above x) := by
    intro r
    obtain ⟨y, hy, t⟩ := ball_right x r
    exact ⟨y, t, hy⟩
  have s := h (show x ∈ closure (below x) ∩ closure (above x) from ⟨l, k⟩)
  have e : below x ∩ above x = ∅ := empty_by fun y a => lt_asymm (show y < x from a.1) a.2
  rw [e, closure_empty em] at s
  exact s

theorem strict_closure_unionOf (x : El F) :
    ProperSub (unionOf (fun r => closure (ball x r)ᶜ))
      (closure (unionOf (fun r => (ball x r)ᶜ))) := by
  obtain ⟨_, _, h, k⟩ := finiteness_needed em x
  refine ⟨closure_unionOf (fun r => (ball x r)ᶜ), fun sub => k ((closed_iff em).mpr ?_)⟩
  have e := funext (fun r => (closed_iff em).mp (h r))
  rw [e] at sub
  exact Set.Subset.antisymm sub sub_closure

end

end TratadoAnalisis.Chapter15
