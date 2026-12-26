import TratadoAnalisis.Chapter15.Scale
import TratadoAnalisis.Chapter15.Sequential

/-! §15.8.9. Caracterizaciones generales bajo elección numerable explícita. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

/-- Hipótesis local de §15.8.9, restringida a familias numerables de partes del portador. -/
def CountableChoice (F : OrderedFieldData.{u}) :=
  ∀ E : Nat → Set (El F), (∀ n, (E n).Nonempty) → ∃ a : RealSeq F, ∀ n, a n ∈ E n

theorem under_countable_choice (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (cc : CountableChoice F) (A : Set (El F)) :
    (∀ x, x ∈ closure A ↔ x ∈ seqClosure A) ∧
    (∀ x, x ∈ derived A ↔ x ∈ seqClosure (A \ {x})) ∧
    (∀ x, x ∈ frontier A ↔ BothSides A x) ∧
    seqClosure A = closure A ∧ (ClosedSet A ↔ SeqClosed A) ∧ (OpenSet A ↔ SeqOpen A) := by
  have convertAll (B : Set (El F)) : closure B ⊆ seqClosure B := by
    intro x h
    obtain ⟨a, k⟩ := cc (fun n => B ∩ ball x (eta F n)) (fun n => h (eta F n))
    exact ⟨a, fun n => (k n).1, squeezed_sequence (fun n => (k n).2) (radius_zero em C)⟩
  exact ⟨fun _ => ⟨fun t => convertAll A t, fun t => seq_sub t⟩,
    fun x => ⟨fun t => convertAll (A \ {x}) t, seq_acc⟩,
    fun _ => ⟨fun t => sides_iff.mpr ⟨convertAll A t.1, convertAll Aᶜ t.2⟩, seq_frontier⟩,
    Set.Subset.antisymm seq_sub (convertAll A), closed_of_seq em (convertAll A),
    open_of_seq em (convertAll Aᶜ)⟩

end

end TratadoAnalisis.Chapter15
