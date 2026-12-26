import TratadoAnalisis.Chapter16.Core

/-! Función por casos para los ejemplos de §§16.1, 16.2, 16.4 y 16.5. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) {P : Prop}

include em in
private theorem piece_rule (P : Prop) (x y : El F) :
    ∃! v, v ∈ F.S ∧ ((P ∧ v = x.val) ∨ (¬P ∧ v = y.val)) := by
  rcases em P with h | h
  · exact ⟨_, ⟨x.mem, Or.inl ⟨h, rfl⟩⟩, fun _ t => (t.2.resolve_right fun k => k.1 h).2⟩
  · exact ⟨_, ⟨y.mem, Or.inr ⟨h, rfl⟩⟩, fun _ t => (t.2.resolve_left fun k => h k.1).2⟩

/-- La regla determina un único valor en el portador aun cuando no
dispongamos de un procedimiento de decisión para la condición. -/
def piece (P : Prop) (x y : El F) := out F _ (piece_rule em P x y)

theorem piece_yes (h : P) (x y : El F) : piece em P x y = x :=
  El.ext (((output_spec (piece_rule em P x y)).2.resolve_right fun t => t.1 h).2)

theorem piece_no (h : ¬ P) (x y : El F) : piece em P x y = y :=
  El.ext (((output_spec (piece_rule em P x y)).2.resolve_left fun t => h t.1).2)

end

end TratadoAnalisis.Chapter16
