import TratadoAnalisis.Chapter0.RelationManuscriptBridges

universe u

open TratadoAnalisis.Chapter0.RelationManuscriptBridges
open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.QuotientPartition
open TratadoAnalisis.Foundations.SetRelations

/-! §0.4.1 se lee con el producto cartesiano del cotejo de §0.3. -/
example (A B R : ZFSet.{u}) :
    IsRelation A B R ↔ R ⊆ ZFSet.prod A B := by
  unfold IsRelation
  rw [cartesianProductFoundational_eq_prod]

/-! §0.4.5 se lee con los mismos productos de §0.3. -/
example (A B C R S : ZFSet.{u}) :
    relationInverse A B R ⊆ ZFSet.prod B A ∧
      relationCompose A B C S R ⊆ ZFSet.prod A C := by
  rw [← cartesianProductFoundational_eq_prod B A, ← cartesianProductFoundational_eq_prod A C]
  exact TA_PRO_00007_inverse_and_compose_typed A B C S R

/-! §0.5.2 sobre una equivalencia presentada como conjunto de pares.
La separación con la orientación del manuscrito caracteriza un único
conjunto, que contiene al representante y está incluido en A. -/
example {A R a : ZFSet.{u}} (hR : IsEquivalenceRelation A R) (ha : a ∈ A) :
    ∃! C : ZFSet.{u},
      (∀ x : ZFSet.{u}, x ∈ C ↔ x ∈ A ∧ Relates R x a) ∧ C ⊆ A ∧ a ∈ C := by
  have he := (isEquivalenceRelation_iff_equivalenceOn hR.1).mp hR
  have hc (x : ZFSet.{u}) :
      x ∈ classOf A (Relates R) a ↔ x ∈ A ∧ Relates R x a :=
    TA_DEF_00015_mem_classOf_iff he ha
  refine ⟨classOf A (Relates R) a, ⟨hc, TA_PRO_00008_classOf_subset_and_self he ha⟩, ?_⟩
  intro C hC
  apply ZFSet.ext
  intro x
  exact (hC.1 x).trans (hc x).symm

example {A R : ZFSet.{u}} (hR : IsEquivalenceRelation A R) :
    IsPartition A (quotientSet A (Relates R)) :=
  TA_THM_00003_quotientSet_isPartition
    ((isEquivalenceRelation_iff_equivalenceOn hR.1).mp hR)

#print axioms TratadoAnalisis.Chapter0.RelationManuscriptBridges.cartesianProductFoundational_eq_prod
#print axioms TratadoAnalisis.Chapter0.RelationManuscriptBridges.quotientSet_exists_unique_by_formula
