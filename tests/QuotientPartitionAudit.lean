import TratadoAnalisis.Foundations.QuotientPartition

/-! Cotejo de los enunciados de §0.5 sobre conjuntos conjuntistas. -/

universe u

open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.QuotientPartition

example {A a b : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) (hb : b ∈ A) :
    classOf A R a = classOf A R b ↔ R a b :=
  classOf_eq_iff hR ha hb

example (A C : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    C ∈ quotientSet A R ↔ C ∈ ZFSet.powerset A ∧ ∃ a ∈ A, C = classOf A R a :=
  ZFSet.mem_sep

example (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (hR : EquivalenceOn A R) :
    let P := quotientSet A R
    P ⊆ ZFSet.powerset A ∧ (∅ : ZFSet.{u}) ∉ P ∧
      (∀ C ∈ P, ∀ D ∈ P, C ≠ D → C ∩ D = ∅) ∧
      ∀ a ∈ A, ∃ C ∈ P, a ∈ C :=
  TA_THM_00003_quotientSet_isPartition hR

/- El vacío no produce el bloque {∅}. -/
example (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    quotientSet ∅ R = ∅ := by
  apply ZFSet.ext
  intro C
  constructor
  · intro h
    obtain ⟨a, ha, _⟩ := mem_quotientSet_iff.mp h
    exact (ZFSet.notMem_empty a ha).elim
  · intro h
    exact (ZFSet.notMem_empty C h).elim

/- Si todos los elementos son equivalentes, hay un único bloque,
igual al portador, siempre que este tenga un elemento. -/
example {A a : ZFSet.{u}} (ha : a ∈ A) :
    quotientSet A (fun _ _ => True) = ({A} : ZFSet.{u}) := by
  have hc (x : ZFSet.{u}) : classOf A (fun _ _ => True) x = A := by
    apply ZFSet.ext
    intro z
    exact ⟨fun h => (ZFSet.mem_sep.mp h).1, fun h => ZFSet.mem_sep.mpr ⟨h, True.intro⟩⟩
  apply ZFSet.ext
  intro C
  constructor
  · intro h
    obtain ⟨x, _, he⟩ := mem_quotientSet_iff.mp h
    exact ZFSet.mem_singleton.mpr (he.trans (hc x))
  · intro h
    exact mem_quotientSet_iff.mpr ⟨a, ha, (ZFSet.mem_singleton.mp h).trans (hc a).symm⟩

#print axioms classOf
#print axioms classOf_eq_iff
#print axioms quotientSet
#print axioms mem_quotientSet_iff
#print axioms TA_DEF_00015_mem_classOf_iff
#print axioms TA_PRO_00008_classOf_subset_and_self
#print axioms TA_PRO_00009_classOf_eq_of_common_member
#print axioms TA_PRO_00009_classOf_inter_empty_of_ne
#print axioms TA_PRO_00009_classOf_eq_or_inter_empty
#print axioms IsPartition
#print axioms TA_PRO_00010_quotientSet_subset
#print axioms TA_THM_00003_quotientSet_isPartition
