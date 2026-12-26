import TratadoAnalisis.Chapter17.Pointwise
import TratadoAnalisis.Chapter17.Images
import TratadoAnalisis.Chapter17.TypedSequences
import TratadoAnalisis.Chapter17.Relative
import TratadoAnalisis.Chapter17.Coefficients
import TratadoAnalisis.Chapter17.Roots
import TratadoAnalisis.Chapter17.UniformExamples
import TratadoAnalisis.Chapter17.Examples

/-! Capítulo 17. Continuidad relativa y uniforme. Interfaz pública. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable {f : RFun D} {m n : Nat}

theorem cont_iff_limits (em : ∀ p : Prop, p ∨ ¬p) :
    Cont f ↔ ∀ a : Point D, a.val ∈ derived D → HasLimit f a.val (f a) := by
  refine ⟨fun h a => (h a).limit, fun h a => ?_⟩
  rcases em (a.val ∈ derived D) with ha | ha
  · exact (continuous_iff_limit em ha).mpr (h a ha)
  · exact continuous_of_not_acc em ha

theorem uniform_criteria (em : ∀ p : Prop, p ∨ ¬p) (h : Uniform f) :
    (∀ a : Point D, SeqContAt f a) ∧
    (∀ V, OpenSet V → RelativeOpen D (effective f V)) ∧
    (∀ V, ClosedSet V → RelativeClosed D (effective f V)) :=
  ⟨fun a => (h.cont a).sequential, cont_open_iff.mp h.cont, (cont_closed_iff em).mp h.cont⟩

/-- Sobre la intersección con el dominio natural, restringir el cociente y
formar el cociente de las restricciones producen los mismos valores. -/
theorem rational_sub (D : Set (El F)) (d : Coeffs F n) :
    nonzeroDomain (polyPrefix D d n) ⊆ nonzeroDomain (polynomial d) :=
  fun _ k => ((rational_domain D d) ▸ k : _ ∈ D ∩ nonzeroDomain (polynomial d)).2

theorem restrict_rational (D : Set (El F)) (c : Coeffs F m) (d : Coeffs F n) :
    restrictFun (rationalFun c d) (rational_sub D d) =
      quotientFun (polyPrefix D c m) (polyPrefix D d n) := rfl

theorem rational_on_bounded (h : BoundedDomain D) (c : Coeffs F m) (d : Coeffs F n)
    (sep : Separated (polyPrefix D d n)) :
    BoundedFun (restrictFun (rationalFun c d) (rational_sub D d)) ∧
    Uniform (restrictFun (rationalFun c d) (rational_sub D d)) := by
  rw [restrict_rational]
  exact ⟨(bounded_uniform_prefix h c m le_rfl).1.quotient sep, uniform_rational h c d sep⟩

end

end TratadoAnalisis.Chapter17
