import TratadoAnalisis.Cauchy.Chapter10Density
import TratadoAnalisis.Comparison.Lower

/-! La traza racional coincide con el lado inferior de cada representante.
Descent enlaza esta descripción con el triple obtenido por descenso. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.CauchyQuotient Cauchy.Chapter09Field Cauchy.Chapter09Order Cauchy.Chapter10Density
open Rationals.Construction Dedekind.Definition

def phi (x : CauchyQuotient.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ hq : q ∈ rationalsTA, (rationalEmbedding q hq).lt x) rationalsTA

theorem phi_subset (x : CauchyQuotient.{u}) : phi x ⊆ rationalsTA :=
  fun _ h => (ZFSet.mem_sep.mp h).1

theorem mem_phi_iff (x : CauchyQuotient.{u}) {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    q ∈ phi x ↔ (rationalEmbedding q hq).lt x := by
  constructor
  · intro h
    obtain ⟨_, _, hlt⟩ := ZFSet.mem_sep.mp h
    exact hlt
  · exact fun h => ZFSet.mem_sep.mpr ⟨hq, hq, h⟩

/-- §10.6.2 con los valores tipados del mismo triple. -/
theorem trace_between (em : ∀ p : Prop, p ∨ ¬p) {x y : CauchyQuotient.{u}} (h : x < y) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      x < rationalEmbedding q hq ∧ rationalEmbedding q hq < y := by
  obtain ⟨q, hq, z, _, hv, hl, hr⟩ := cauchy_embedding_between em x.property y.property
    ⟨(cauchyOrder_iff x y).mpr h.1, fun e => h.2 (Subtype.ext e)⟩
  obtain ⟨_, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hv
  exact ⟨q, hq, ⟨(cauchyOrder_iff x _).mp hl.1, fun e => hl.2 (congrArg Subtype.val e)⟩,
    ⟨(cauchyOrder_iff _ y).mp hr.1, fun e => hr.2 (congrArg Subtype.val e)⟩⟩

theorem phi_ofSequence (em : ∀ p : Prop, p ∨ ¬p) (a : RationalCauchySequence.{u}) :
    phi (ofSequence a) = lower a.val := by
  apply ZFSet.ext
  intro q
  constructor
  · intro h
    have hq := phi_subset (ofSequence a) h
    exact (mem_lower_iff em a hq).mpr ((mem_phi_iff _ hq).mp h)
  · intro h
    have hq := (ZFSet.mem_sep.mp h).1
    exact (mem_phi_iff _ hq).mpr ((mem_lower_iff em a hq).mp h)

/-- 11.2.1. La igualdad de clases transporta toda la traza racional. -/
theorem lower_congr (em : ∀ p : Prop, p ∨ ¬p) {a b : RationalCauchySequence.{u}}
    (h : CauchyEquivalent a b) : lower a.val = lower b.val := by
  rw [← phi_ofSequence em a, ← phi_ofSequence em b, ofSequence_eq_iff.mpr h]

theorem phi_mem (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    phi x ∈ dedekindCutsTA := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  rw [phi_ofSequence em]
  exact lower_mem a

end TratadoAnalisis.Comparison
