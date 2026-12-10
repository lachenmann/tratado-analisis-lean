import TratadoAnalisis.Foundations.SetRelations

/-!
Puentes extensionales para §0.6. Se reutilizan los triples y grafos
conjuntistas ya construidos. No se introduce un evaluador ni una elección
de valores.
-/

namespace TratadoAnalisis.Chapter0.FunctionManuscriptBridges

universe u

open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionInverse
open TratadoAnalisis.Foundations.SetRelations

/-- §0.6.1 en la forma del manuscrito: inclusión del grafo y valor único. -/
theorem functionTriple_iff_graph_subset_and_unique {A B G : ZFSet.{u}} :
    IsFunctionTriple A B (functionTriple A B G) ↔
      G ⊆ cartesianProductFoundational A B ∧
        ∀ a ∈ A, ∃! b : ZFSet.{u}, b ∈ B ∧ ZFSet.pair a b ∈ G := by
  rw [TA_DEF_00018_functionTriple_iff]
  constructor
  · intro hG
    exact ⟨functionGraph_subset_product hG, hG.2⟩
  · rintro ⟨hsub, hu⟩
    refine ⟨?_, hu⟩
    intro p hp
    have hprod := hsub hp
    exact (ZFSet.mem_sep.mp hprod).2

/-- La comparación por pares da igualdad de conjuntos cuando ambos
grafos están tipados. No se omiten posibles elementos que no sean pares. -/
theorem graph_eq_of_typed_pairs {A B G H : ZFSet.{u}}
    (hG : IsRelation A B G) (hH : IsRelation A B H)
    (h : ∀ a ∈ A, ∀ b ∈ B, Relates G a b ↔ Relates H a b) : G = H := by
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    have hprod := hG hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (ZFSet.mem_sep.mp hprod).2
    exact (h a ha b hb).mp hp
  · intro hp
    have hprod := hH hp
    obtain ⟨a, ha, b, hb, rfl⟩ := (ZFSet.mem_sep.mp hprod).2
    exact (h a ha b hb).mpr hp

/-- §0.6.4: la composición se identifica con el triple cuyo grafo es
literalmente la composición relacional de los grafos iniciales. -/
theorem composeTriple_eq_relationCompose_triple {A B C f g R S : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hg : IsFunctionTriple B C g)
    (hfR : f = functionTriple A B R) (hgS : g = functionTriple B C S) :
    composeTriple A B C g f = functionTriple A C (relationCompose A B C S R) := by
  obtain ⟨G, hG, hfunc⟩ := composeTriple_isFunction hf hg
  have hEq : G = relationCompose A B C S R :=
    graph_eq_of_typed_pairs (functionGraph_subset_product hfunc)
      (TA_PRO_00007_inverse_and_compose_typed A B C S R).2
      (fun a ha c hc =>
        (functionValue_iff_graph hG).symm.trans (composeTriple_value_iff_relates hfR hgS ha hc hg))
  exact hG.trans (congrArg (functionTriple A C) hEq)

/-- §§0.6.7–8: la inversión de una biyección tiene por grafo la
relación inversa, como igualdad extensional de conjuntos. -/
theorem inverseTriple_eq_relationInverse_triple {A B f R : ZFSet.{u}}
    (hf : BijectiveTriple A B f) (hfR : f = functionTriple A B R) :
    inverseTriple A B f hf = functionTriple B A (relationInverse A B R) := by
  obtain ⟨G, hG, hfunc⟩ := inverseTriple_isFunction hf
  have hEq : G = relationInverse A B R :=
    graph_eq_of_typed_pairs (functionGraph_subset_product hfunc)
      (TA_PRO_00007_inverse_and_compose_typed A B A R R).1
      (fun b hb a ha =>
        (functionValue_iff_graph hG).symm.trans (inverseTriple_value_iff_relates hf hfR ha hb))
  exact hG.trans (congrArg (functionTriple B A) hEq)

end TratadoAnalisis.Chapter0.FunctionManuscriptBridges
