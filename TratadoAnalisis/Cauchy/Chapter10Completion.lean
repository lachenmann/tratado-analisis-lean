import TratadoAnalisis.Cauchy.OrderedCompletion
import TratadoAnalisis.Cauchy.Chapter09Field
import TratadoAnalisis.Abstract.CompletenessEquivalences

/-! §§10.5.9 y 10.6.1. La completitud obtenida por bisección en el cociente
satisface las definiciones relacionales de §§4.6.1 y 4.8.2. -/

namespace TratadoAnalisis.Cauchy.Chapter10Completion

universe u

open Chapter09Order Chapter09Field CauchyQuotient
open AbstractCompleteness AbstractCompleteness.Equivalences AbstractCompleteness.Chapter04Completion

theorem upperBound_iff {A : ZFSet.{u}} (hA : A ⊆ cauchyQuotientTA)
    (b : CauchyQuotient.{u}) :
    IsUpperBound A b ↔ Manual0008.IsUpperBound cauchyQuotientTA A CauchyLE b.val := by
  constructor
  · intro hb
    exact ⟨b.property, fun x hx =>
      (cauchyOrder_iff ⟨x, hA hx⟩ b).mpr (hb ⟨x, hA hx⟩ hx)⟩
  · exact fun hb x hx => (cauchyOrder_iff x b).mp (hb.2 x.val hx)

theorem supremum_iff {A : ZFSet.{u}} (hA : A ⊆ cauchyQuotientTA)
    (s : CauchyQuotient.{u}) :
    IsSupremum A s ↔ Manual0008.IsSupremum cauchyQuotientTA A CauchyLE s.val := by
  constructor
  · intro hs
    refine ⟨(upperBound_iff hA s).mp hs.1, ?_⟩
    intro b hb
    let c : CauchyQuotient := ⟨b, hb.1⟩
    exact (cauchyOrder_iff s c).mpr (hs.2 c ((upperBound_iff hA c).mpr hb))
  · intro hs
    exact ⟨(upperBound_iff hA s).mpr hs.1, fun b hb =>
      (cauchyOrder_iff s b).mp (hs.2 b.val ((upperBound_iff hA b).mp hb))⟩

/-- Con un testigo de pertenencia, el cambio de presentación es constructivo. -/
theorem supremumProperty_iff_positive :
    CauchySupremumProperty.{u} ↔ HasSupremumPropertyPositive cauchyQuotientTA.{u} CauchyLE := by
  constructor
  · rintro h A hA ha ⟨b, hb⟩
    let c : CauchyQuotient := ⟨b, hb.1⟩
    obtain ⟨s, hs⟩ := h A (fun _ hx => hA hx) ha ⟨c, (upperBound_iff hA c).mpr hb⟩
    exact ⟨s.val, (supremum_iff hA s).mp hs⟩
  · rintro h A hA ha ⟨b, hb⟩
    have hsub : A ⊆ cauchyQuotientTA := fun _ hx => hA _ hx
    obtain ⟨s, hs⟩ := h A hsub ha ⟨b.val, (upperBound_iff hsub b).mp hb⟩
    exact ⟨⟨s, hs.1.1⟩, (supremum_iff hsub ⟨s, hs.1.1⟩).mpr hs⟩

/-- El paso de A ≠ ∅ a un testigo usa el tercero excluido. -/
theorem cauchyCompleteOrderedField (em : ∀ p : Prop, p ∨ ¬p) :
    Manual0008.IsCompleteOrderedFieldFoundational cauchyQuotientTA.{u} zero.val one.val
      CauchyAdd CauchyMul CauchyLE :=
  ⟨cauchyOrderedField em, (supremum_iff_positive em _ _).mpr
    (supremumProperty_iff_positive.mp (cauchy_supremum_property em))⟩

/-- La completación del cociente con el mismo triple racional de §9.10.4. -/
theorem cauchy_rational_ordered_completion (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion cauchyQuotientTA.{u} zero.val one.val
      CauchyAdd CauchyMul CauchyLE rationalEmbeddingFunction :=
  ⟨cauchyCompleteOrderedField em, rationalEmbeddingFunction_orderedFieldTriple em⟩

end TratadoAnalisis.Cauchy.Chapter10Completion
