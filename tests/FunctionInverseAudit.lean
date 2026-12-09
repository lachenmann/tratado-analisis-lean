import TratadoAnalisis.Foundations.FunctionInverse

/-! Cotejo del teorema de invertibilidad (§0.6.7) y sus definiciones. -/

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionInverse

/- El enunciado editorial cuantifica sobre triples e impone ambas identidades. -/
example (A B f : ZFSet.{u}) (hf : IsFunctionTriple A B f) :
    BijectiveTriple A B f ↔ ∃! g : ZFSet.{u}, IsFunctionTriple B A g ∧
      composeTriple A B A g f = identityTriple A ∧
      composeTriple B A B f g = identityTriple B :=
  TA_THM_00004_bijective_iff_existsUnique_inverse hf

example {A B f G a b : ZFSet.{u}} (hf : BijectiveTriple A B f)
    (hG : f = functionTriple A B G) :
    FunctionValue B A (inverseTriple A B f hf) b a ↔ ZFSet.pair a b ∈ G :=
  inverseTriple_graph_iff hf hG

/- La inversa intercambia dominio y codominio, incluso para conjuntos unitarios distintos. -/
example (a b : ZFSet.{u}) :
    let A : ZFSet.{u} := {a}
    let B : ZFSet.{u} := {b}
    let f := functionOfRelation A B (fun _ y => y = b)
    ∃ hf : BijectiveTriple A B f, FunctionValue B A (inverseTriple A B f hf) b a := by
  intro A B f
  have ha : a ∈ A := ZFSet.mem_singleton.mpr rfl
  have hb : b ∈ B := ZFSet.mem_singleton.mpr rfl
  have hf : IsFunctionTriple A B f := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro x _
    exact ⟨b, ⟨hb, rfl⟩, fun _ h => h.2⟩
  have hab : FunctionValue A B f a b := functionOfRelation_value_iff.mpr ⟨ha, hb, rfl⟩
  have hBij : BijectiveTriple A B f := by
    refine ⟨⟨hf, ?_⟩, ⟨hf, ?_⟩⟩
    · intro x x' y hx hx'
      have hxA : x ∈ A := (functionOfRelation_value_iff.mp hx).1
      have hx'A : x' ∈ A := (functionOfRelation_value_iff.mp hx').1
      exact (ZFSet.mem_singleton.mp hxA).trans (ZFSet.mem_singleton.mp hx'A).symm
    · intro y hy
      rw [ZFSet.mem_singleton.mp hy]
      exact ⟨a, ha, hab⟩
  exact ⟨hBij, (inverseTriple_value_iff hBij).mpr hab⟩

/- El dominio vacío no hace vacua la condición de sobreyectividad. -/
example (b : ZFSet.{u}) :
    let A : ZFSet.{u} := ∅
    let B : ZFSet.{u} := {b}
    let f := functionOfRelation A B (fun _ _ => False)
    ¬ ∃ g : ZFSet.{u}, IsTwoSidedInverse A B f g := by
  intro A B f
  have hf : IsFunctionTriple A B f := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro a ha
    exact (ZFSet.notMem_empty a ha).elim
  rintro ⟨g, hg⟩
  obtain ⟨a, ha, _⟩ := (bijectiveTriple_of_inverse hf hg).2.2 b (ZFSet.mem_singleton.mpr rfl)
  exact ZFSet.notMem_empty a ha

#print axioms InjectiveTriple
#print axioms BijectiveTriple
#print axioms IsTwoSidedInverse
#print axioms inverseTriple
#print axioms inverseTriple_isFunction
#print axioms inverseTriple_value_iff
#print axioms inverseTriple_graph_iff
#print axioms inverseTriple_isTwoSided
#print axioms bijectiveTriple_of_inverse
#print axioms twoSidedInverse_unique
#print axioms TA_THM_00004_bijective_iff_existsUnique_inverse
