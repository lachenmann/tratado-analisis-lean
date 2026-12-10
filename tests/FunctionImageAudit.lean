import TratadoAnalisis.Foundations.FunctionImage
import TratadoAnalisis.Foundations.FunctionInverse
import TratadoAnalisis.Abstract.CompletenessEquivalences

/-! Cotejo de §§0.6.9–10 sobre triples conjuntistas, no funciones tipadas. -/

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.FunctionImage
open TratadoAnalisis.Foundations.FunctionInverse (InjectiveTriple)
open TratadoAnalisis.AbstractCompleteness.Equivalences (FamilyImage)

example (A B f X Y a b : ZFSet.{u}) :
    (b ∈ functionImage A B f X ↔ b ∈ B ∧ ∃ x ∈ X, FunctionValue A B f x b) ∧
    (a ∈ functionPreimage A B f Y ↔ a ∈ A ∧ ∃ y ∈ Y, FunctionValue A B f a y) :=
  ⟨mem_functionImage_iff, mem_functionPreimage_iff⟩

example {A B f G : ZFSet.{u}} (hG : f = functionTriple A B G) (X : ZFSet.{u}) :
    functionImage A B f X = FamilyImage X B G :=
  functionImage_eq_graph_image hG X

example {A B f Y Z : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hY : Y ⊆ B) (hZ : Z ⊆ B) :
    (functionPreimage A B f (Y ∪ Z) = functionPreimage A B f Y ∪ functionPreimage A B f Z) ∧
    (functionPreimage A B f (Y ∩ Z) = functionPreimage A B f Y ∩ functionPreimage A B f Z) ∧
    (functionPreimage A B f (B \ Y) = A \ functionPreimage A B f Y) :=
  TA_PRO_00013_preimage_laws hf hY hZ

/- La preimagen se forma incluso para una función constante no inyectiva. -/
example (A b x y : ZFSet.{u}) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    let B : ZFSet.{u} := {b}
    let f := functionOfRelation A B (fun _ c => c = b)
    IsFunctionTriple A B f ∧ ¬ InjectiveTriple A B f ∧
      functionPreimage A B f B = A := by
  intro B f
  have hb : b ∈ B := ZFSet.mem_singleton.mpr rfl
  have hf : IsFunctionTriple A B f := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro a _
    exact ⟨b, ⟨hb, rfl⟩, fun _ h => h.2⟩
  have hval : ∀ a ∈ A, FunctionValue A B f a b :=
    fun a ha => functionOfRelation_value_iff.mpr ⟨ha, hb, rfl⟩
  refine ⟨hf, fun h => hne (h.2 (hval x hx) (hval y hy)), ?_⟩
  apply ZFSet.ext
  intro a
  exact ⟨fun h => (mem_functionPreimage_iff.mp h).1,
    fun ha => mem_functionPreimage_iff.mpr ⟨ha, b, hb, hval a ha⟩⟩

#print axioms functionImage
#print axioms functionPreimage
#print axioms mem_functionImage_iff
#print axioms mem_functionPreimage_iff
#print axioms functionImage_eq_graph_image
#print axioms mem_functionPreimage_graph_iff
#print axioms functionPreimage_union
#print axioms functionPreimage_inter
#print axioms functionPreimage_complement
#print axioms TA_PRO_00013_preimage_laws
