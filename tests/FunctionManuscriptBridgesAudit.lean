import TratadoAnalisis.Chapter0.FunctionManuscriptBridges

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.UnaryQuotient
open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.SetRelations

/-! El codominio forma parte del objeto, aunque el dominio sea vacío
y el grafo sea el mismo en ambos triples. -/
example {B C : ZFSet.{u}} (hne : B ≠ C) :
    functionTriple ∅ B ∅ ≠ functionTriple ∅ C ∅ :=
  fun h => hne (functionTriple_eq_iff.mp h).2.1

/-! El descenso existente admite la equivalencia presentada como
conjunto de pares de §0.4, sin cambiar el cociente ni sus operaciones. -/
example {A B R φ : ZFSet.{u}} (hR : IsEquivalenceRelation A R)
    (hφ : IsFunctionTriple A B φ) (h : RespectsUnaryQuotient A B (Relates R) φ) :
    ∃! ψ : ZFSet.{u}, IsFunctionTriple (quotientSet A (Relates R)) B ψ ∧
      composeTriple A (quotientSet A (Relates R)) B ψ
        (quotientProjection A (Relates R)) = φ :=
  TA_THM_00005_unary_quotient A B (Relates R) φ
    ((isEquivalenceRelation_iff_equivalenceOn hR.1).mp hR) hφ h

#print axioms TratadoAnalisis.Chapter0.FunctionManuscriptBridges.functionTriple_iff_graph_subset_and_unique
#print axioms TratadoAnalisis.Chapter0.FunctionManuscriptBridges.graph_eq_of_typed_pairs
#print axioms TratadoAnalisis.Chapter0.FunctionManuscriptBridges.composeTriple_eq_relationCompose_triple
#print axioms TratadoAnalisis.Chapter0.FunctionManuscriptBridges.inverseTriple_eq_relationInverse_triple
