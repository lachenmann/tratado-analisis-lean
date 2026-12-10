import TratadoAnalisis.Foundations.SetRelations
import TratadoAnalisis.Abstract.CompletenessEquivalences

/-! Cotejo de §0.4 sobre relaciones que son conjuntos de pares. -/

universe u

open TratadoAnalisis.Foundations.SetRelations
open TratadoAnalisis.Foundations.BinaryQuotient (classOf classOf_eq_iff)
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational mem_cartesianProductFoundational)
open TratadoAnalisis.AbstractCompleteness.Equivalences (FamilyImage)

example (A B R a b : ZFSet.{u}) :
    (a ∈ relationDomain A B R ↔ a ∈ A ∧ ∃ b ∈ B, ZFSet.pair a b ∈ R) ∧
    (b ∈ relationRange A B R ↔ b ∈ B ∧ ∃ a ∈ A, ZFSet.pair a b ∈ R) :=
  ⟨mem_relationDomain_iff, mem_relationRange_iff⟩

example (A B C R S : ZFSet.{u}) (_hR : IsRelation A B R) (_hS : IsRelation B C S) :
    relationInverse A B R ⊆ cartesianProductFoundational B A ∧
      relationCompose A B C S R ⊆ cartesianProductFoundational A C :=
  TA_PRO_00007_inverse_and_compose_typed A B C S R

example (A B R : ZFSet.{u}) : relationRange A B R = FamilyImage A B R := rfl

example {A R a b : ZFSet.{u}} (hR : IsEquivalenceRelation A R) (ha : a ∈ A) (hb : b ∈ A) :
    classOf A (Relates R) a = classOf A (Relates R) b ↔ ZFSet.pair a b ∈ R :=
  classOf_eq_iff ((isEquivalenceRelation_iff_equivalenceOn hR.1).mp hR) ha hb

/- La composición usa el testigo en el conjunto intermedio. -/
example (a b c : ZFSet.{u}) :
    Relates
      (relationCompose ({a} : ZFSet.{u}) ({b} : ZFSet.{u}) ({c} : ZFSet.{u})
        ({ZFSet.pair b c} : ZFSet.{u}) ({ZFSet.pair a b} : ZFSet.{u})) a c := by
  apply relates_relationCompose_iff.mpr
  exact ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl,
    b, ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩

/- Una relación sí puede asociar dos valores distintos a la misma entrada. -/
example (a b c : ZFSet.{u}) (hne : b ≠ c) :
    ∃ R : ZFSet.{u}, IsRelation ({a} : ZFSet.{u}) (({b} : ZFSet.{u}) ∪ {c}) R ∧
      Relates R a b ∧ Relates R a c ∧ b ≠ c := by
  refine ⟨cartesianProductFoundational {a} (({b} : ZFSet.{u}) ∪ {c}), fun _ h => h, ?_, ?_, hne⟩
  · exact mem_cartesianProductFoundational.mpr
      ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_singleton.mpr rfl))⟩
  · exact mem_cartesianProductFoundational.mpr
      ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))⟩

#print axioms IsRelation
#print axioms Relates
#print axioms relates_mem
#print axioms relationDomain
#print axioms relationRange
#print axioms mem_relationDomain_iff
#print axioms mem_relationRange_iff
#print axioms relationInverse
#print axioms relates_relationInverse_iff
#print axioms relationCompose
#print axioms relates_relationCompose_iff
#print axioms TA_PRO_00007_inverse_and_compose_typed
#print axioms RelReflexive
#print axioms RelSymmetric
#print axioms RelAntisymmetric
#print axioms RelTransitive
#print axioms RelTotal
#print axioms IsEquivalenceRelation
#print axioms isEquivalenceRelation_iff_equivalenceOn
#print axioms composeTriple_value_iff_relates
#print axioms inverseTriple_value_iff_relates
