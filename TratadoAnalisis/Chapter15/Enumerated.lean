import TratadoAnalisis.Chapter15.Scale
import TratadoAnalisis.Chapter15.Sequential

/-! §§15.8.6–8 y 15.8.11. Aproximantes de índice mínimo y dos lados densamente enumerados. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

variable {e : RealSeq F}

def Enumerates (e : RealSeq F) (A : Set (El F)) := ∀ y, y ∈ A ↔ ∃ n, e n = y

theorem enumerated_mem (h : Enumerates e A) (n : Nat) : e n ∈ A :=
  (h _).mpr ⟨n, rfl⟩

theorem enumerated_nonempty (h : Enumerates e A) : A.Nonempty := ⟨_, enumerated_mem h 0⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
/-- Se recupera el valor en el primer índice admisible. El índice se usa
sólo en proposiciones, sin convertir una existencia lógica en datos. -/
theorem first_unique (e : RealSeq F) (P : Nat → Prop) (h : ∃ n, P n) :
    ∃! v, v ∈ F.S ∧ ∃ i, LeastIndex P i ∧ v = (e i).val := by
  obtain ⟨i, hi, hu⟩ := least_unique em h
  refine ⟨_, ⟨(e i).mem, i, hi, rfl⟩, ?_⟩
  rintro v ⟨_, j, hj, rfl⟩
  rw [hu j hj]

def firstValue (e : RealSeq F) (P : Nat → Prop) (h : ∃ n, P n) : El F :=
  out F _ (first_unique em e P h)

theorem first_spec (e : RealSeq F) (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ i, LeastIndex P i ∧ firstValue em e P h = e i := by
  obtain ⟨i, hi, t⟩ := (output_spec (first_unique em e P h)).2
  exact ⟨i, hi, El.ext t⟩

def Hits (e : RealSeq F) (A : Set (El F)) (x : El F) (n i : Nat) :=
  e i ∈ A ∧ e i ∈ ball x (eta F n)

theorem hits_exist (h : A ⊆ B) (k : Enumerates e B) (t : x ∈ closure A) (n : Nat) :
    ∃ i, Hits e A x n i := by
  obtain ⟨y, a, b⟩ := t (eta F n)
  obtain ⟨i, rfl⟩ := (k y).mp (h a)
  exact ⟨i, a, b⟩

def approximate (h : A ⊆ B) (k : Enumerates e B) (t : x ∈ closure A) : RealSeq F :=
  fun n => firstValue em e (Hits e A x n) (hits_exist h k t n)

theorem approximate_spec (h : A ⊆ B) (k : Enumerates e B) (t : x ∈ closure A) (n : Nat) :
    ∃ i, LeastIndex (Hits e A x n) i ∧ approximate em h k t n = e i :=
  first_spec em _ _ _

theorem approximate_hit (h : A ⊆ B) (k : Enumerates e B) (t : x ∈ closure A) (n : Nat) :
    approximate em h k t n ∈ A ∧ approximate em h k t n ∈ ball x (eta F n) := by
  obtain ⟨i, hi, a⟩ := approximate_spec em h k t n
  rw [a]
  exact hi.1

include C in
theorem approximate_limit (h : A ⊆ B) (k : Enumerates e B) (t : x ∈ closure A) :
    approximate em h k t ⟶ᵣ x :=
  squeezed_sequence (fun n => (approximate_hit em h k t n).2) (radius_zero em C)

include em C

theorem seq_covered (h : A ⊆ B) (k : Enumerates e B) : closure A ⊆ seqClosure A :=
  fun _ t => ⟨_, fun n => (approximate_hit em h k t n).1, approximate_limit em C h k t⟩

theorem enumerated_closure (k : Enumerates e A) : x ∈ closure A ↔ x ∈ seqClosure A :=
  ⟨fun h => seq_covered em C (fun _ t => t) k h, fun h => seq_sub h⟩

theorem enumerated_acc (k : Enumerates e A) :
    x ∈ derived A ↔ x ∈ seqClosure (A \ {x}) :=
  ⟨fun h => seq_covered em C (A := A \ {x}) (fun _ t => t.1) k h, seq_acc⟩

theorem enumerated_closed (k : Enumerates e A) : ClosedSet A ↔ SeqClosed A :=
  closed_of_seq em (seq_covered em C (fun _ t => t) k)

theorem enumerated_open (k : Enumerates e Aᶜ) : OpenSet A ↔ SeqOpen A :=
  open_of_seq em (seq_covered em C (fun _ t => t) k)

theorem seq_dense_side (h : D ⊆ A) (k : A ⊆ closure D) (t : Enumerates e D) :
    closure A ⊆ seqClosure A :=
  fun _ a => seq_mono h ((enumerated_closure em C t).mp (least_closed em (closed_closure em D) k a))

theorem dense_sides {E : Set (El F)} {f : RealSeq F}
    (h : D ⊆ A) (k : A ⊆ closure D) (t : Enumerates e D)
    (l : E ⊆ Aᶜ) (m : Aᶜ ⊆ closure E) (s : Enumerates f E) :
    x ∈ frontier A ↔ BothSides A x :=
  ⟨fun a => sides_iff.mpr ⟨seq_dense_side em C h k t a.1,
    seq_dense_side em C l m s a.2⟩, seq_frontier⟩

end

end TratadoAnalisis.Chapter15
