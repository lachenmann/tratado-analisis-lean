import TratadoAnalisis.Foundations.IndexedFamily
import TratadoAnalisis.Foundations.RelationalFunctions
import TratadoAnalisis.Abstract.CompletenessEquivalences

/-! Cotejo de la Definición 0.6.16 y de la convención de índices vacíos. -/

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.IndexedFamily
open TratadoAnalisis.AbstractCompleteness.Equivalences (FamilyImage mem_familyImage_iff)

example {I X f G : ZFSet.{u}} (hf : IsIndexedFamily I X f) (hG : f = functionTriple I X G) :
    indexedFamilyRange I X f = FamilyImage I X G := by
  apply ZFSet.ext
  intro x
  rw [mem_indexedFamilyRange_iff hf, mem_familyImage_iff]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hf) hv,
      i, hi, (functionValue_iff_graph hG).mp hv⟩
  · rintro ⟨_, i, hi, hv⟩
    exact ⟨i, hi, (functionValue_iff_graph hG).mpr hv⟩

example (I U f x : ZFSet.{u}) (hf : IsIndexedSetFamily I U f) :
    (x ∈ indexedUnion I U f ↔
      ∃ i ∈ I, ∃ S : ZFSet.{u}, FunctionValue I (ZFSet.powerset U) f i S ∧ x ∈ S) ∧
    (x ∈ indexedInter I U f ↔ x ∈ U ∧
      ∀ i ∈ I, ∀ S : ZFSet.{u}, FunctionValue I (ZFSet.powerset U) f i S → x ∈ S) :=
  ⟨mem_indexedUnion_iff hf, mem_indexedInter_iff⟩

/- El conjunto ambiente se conserva en la intersección de una familia vacía. -/
example (U : ZFSet.{u}) :
    let f := functionOfRelation ∅ (ZFSet.powerset U) (fun _ _ => False)
    IsIndexedSetFamily ∅ U f ∧ indexedUnion ∅ U f = ∅ ∧ indexedInter ∅ U f = U := by
  intro f
  refine ⟨?_, indexedFamily_empty U f⟩
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro i hi
  exact (ZFSet.notMem_empty i hi).elim

/- Con un solo índice, las dos operaciones recuperan el subconjunto dado. -/
example (i S U : ZFSet.{u}) (hS : S ⊆ U) :
    let I : ZFSet.{u} := {i}
    let f := functionOfRelation I (ZFSet.powerset U) (fun _ T => T = S)
    indexedUnion I U f = S ∧ indexedInter I U f = S := by
  intro I f
  have hi : i ∈ I := ZFSet.mem_singleton.mpr rfl
  have hp : S ∈ ZFSet.powerset U := ZFSet.mem_powerset.mpr hS
  have hf : IsIndexedSetFamily I U f := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro j _
    exact ⟨S, ⟨hp, rfl⟩, fun _ h => h.2⟩
  have hv : FunctionValue I (ZFSet.powerset U) f i S :=
    functionOfRelation_value_iff.mpr ⟨hi, hp, rfl⟩
  constructor
  · apply ZFSet.ext
    intro x
    rw [mem_indexedUnion_iff hf]
    refine ⟨?_, fun hx => ⟨i, hi, S, hv, hx⟩⟩
    rintro ⟨j, _, T, hT, hx⟩
    exact (functionOfRelation_value_iff.mp hT).2.2 ▸ hx
  · apply ZFSet.ext
    intro x
    rw [mem_indexedInter_iff]
    refine ⟨fun hx => hx.2 i hi S hv, ?_⟩
    intro hx
    refine ⟨hS hx, ?_⟩
    intro j _ T hT
    exact (functionOfRelation_value_iff.mp hT).2.2.symm ▸ hx

#print axioms IsIndexedFamily
#print axioms IsIndexedSetFamily
#print axioms indexedSetFamily_value_exists_unique
#print axioms indexedFamilyRange
#print axioms mem_indexedFamilyRange_iff
#print axioms mem_indexedFamilyRange_graph_iff
#print axioms indexedUnion
#print axioms indexedInter
#print axioms mem_indexedUnion_iff
#print axioms mem_indexedInter_iff
#print axioms indexedUnion_subset
#print axioms indexedFamily_empty
