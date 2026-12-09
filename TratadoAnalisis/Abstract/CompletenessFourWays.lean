import TratadoAnalisis.Abstract.CompletenessEquivalences
import TratadoAnalisis.Abstract.InfimumManual0008

/-!
# Cuatro formulaciones de completitud

TA-COR-00014 (Corolario 4.7.5). Se añade la vuelta de ínfimo a supremo
por la imagen conjuntista de los opuestos. Las versiones con testigos
de habitabilidad no requieren tercero excluido. Las formulaciones
editoriales por no vaciedad se recuperan con el parámetro explícito em.
-/

namespace TratadoAnalisis.AbstractCompleteness.Equivalences

universe u

open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates

/-- Todo subconjunto no vacío y acotado inferiormente posee ínfimo. -/
def HasInfimumProperty (F : ZFSet.{u})
    (le : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ A : ZFSet.{u}, A ⊆ F → A ≠ ∅ →
    (∃ b : ZFSet.{u}, IsLowerBound F A le b) →
    ∃ t : ZFSet.{u}, IsInfimum F A le t

/-- La propiedad del ínfimo con testigo de habitabilidad. -/
def HasInfimumPropertyPositive (F : ZFSet.{u})
    (le : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ A : ZFSet.{u}, A ⊆ F → (∃ a : ZFSet.{u}, a ∈ A) →
    (∃ b : ZFSet.{u}, IsLowerBound F A le b) →
    ∃ t : ZFSet.{u}, IsInfimum F A le t

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

private theorem exists_local_opposite
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x : ZFSet.{u}} (hx : x ∈ F) :
    ∃ nx : ZFSet.{u}, IsAdditiveOpposite F zero add x nx := by
  obtain ⟨nx, hnx, hxn, hnx'⟩ := h.1.1.2.2.2.2.2 x hx
  exact ⟨nx, hx, hnx, hxn, hnx'⟩

private theorem negativeImage_inhabited
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {A : ZFSet.{u}} (hA : A ⊆ F) (ha : ∃ a : ZFSet.{u}, a ∈ A) :
    ∃ na : ZFSet.{u}, na ∈ NegativeImage F zero A add := by
  obtain ⟨a, haA⟩ := ha
  obtain ⟨na, hn⟩ := exists_local_opposite h (hA haA)
  exact ⟨na, opposite_mem_negativeImage_manual F zero A add a na haA hn⟩

-- Una cota superior b de A se convierte en cota inferior -b de -A.
private theorem negativeImage_lower_of_original_upper
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {A b nb : ZFSet.{u}} (hb : IsUpperBound F A le b)
    (hn : IsAdditiveOpposite F zero add b nb) :
    IsLowerBound F (NegativeImage F zero A add) le nb := by
  refine ⟨hn.2.1, ?_⟩
  intro y hy
  obtain ⟨_, x, hx, hxy⟩ := (mem_negativeImage_iff F zero A add y).mp hy
  exact opposite_reverses_le_manual F zero one add mul le x b y nb
    h (hb.2 x hx) hxy hn

-- Una cota inferior t de -A se convierte en cota superior -t de A.
private theorem original_upper_of_negativeImage_lower
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {A t nt : ZFSet.{u}} (hA : A ⊆ F)
    (ht : IsLowerBound F (NegativeImage F zero A add) le t)
    (hn : IsAdditiveOpposite F zero add t nt) : IsUpperBound F A le nt := by
  refine ⟨hn.2.1, ?_⟩
  intro x hx
  obtain ⟨nx, hnx⟩ := exists_local_opposite h (hA hx)
  have hnxA := opposite_mem_negativeImage_manual F zero A add x nx hx hnx
  exact opposite_reverses_le_manual F zero one add mul le t nx nt x
    h (ht.2 nx hnxA) hn (opposite_symm_manual F zero add x nx hnx)

/-- El opuesto de un ínfimo de -A es el supremo de A. -/
theorem supremum_from_infimum_positive
    (h : IsOrderedFieldFoundational F zero one add mul le)
    (hi : HasInfimumPropertyPositive F le) : HasSupremumPropertyPositive F le := by
  intro A hA ha hbounded
  obtain ⟨b, hb⟩ := hbounded
  obtain ⟨nb, hnb⟩ := exists_local_opposite h hb.1
  obtain ⟨t, ht⟩ := hi (NegativeImage F zero A add)
    (negativeImage_subset_manual F zero A add) (negativeImage_inhabited h hA ha)
    ⟨nb, negativeImage_lower_of_original_upper h hb hnb⟩
  obtain ⟨nt, hnt⟩ := exists_local_opposite h ht.1.1
  refine ⟨nt, original_upper_of_negativeImage_lower h hA ht.1 hnt, ?_⟩
  intro c hc
  obtain ⟨nc, hnc⟩ := exists_local_opposite h hc.1
  have hnc_le_t := ht.2 nc (negativeImage_lower_of_original_upper h hc hnc)
  exact opposite_reverses_le_manual F zero one add mul le nc t c nt h
    hnc_le_t (opposite_symm_manual F zero add c nc hnc) hnt

/-- Versión con habitabilidad de TA-PRO-00076. -/
theorem infimum_from_supremum_positive
    (h : IsOrderedFieldFoundational F zero one add mul le)
    (hs : HasSupremumPropertyPositive F le) : HasInfimumPropertyPositive F le := by
  intro A hA ha hbounded
  obtain ⟨b, hb⟩ := hbounded
  obtain ⟨nb, hnb⟩ := exists_local_opposite h hb.1
  obtain ⟨s, hsup⟩ := hs (NegativeImage F zero A add)
    (negativeImage_subset_manual F zero A add) (negativeImage_inhabited h hA ha)
    ⟨nb, negativeImage_upper_of_lower_manual F zero one A add mul le b nb h hb hnb⟩
  obtain ⟨ns, hns⟩ := exists_local_opposite h hsup.1.1
  refine ⟨ns, negativeImage_lower_of_upper_manual F zero one A add mul le s ns hA h hsup.1 hns, ?_⟩
  intro c hc
  obtain ⟨nc, hnc⟩ := exists_local_opposite h hc.1
  have hs_le_nc := hsup.2 nc
    (negativeImage_upper_of_lower_manual F zero one A add mul le c nc h hc hnc)
  exact opposite_reverses_le_manual F zero one add mul le s nc ns c h
    hs_le_nc hns (opposite_symm_manual F zero add c nc hnc)

/-- El núcleo común de las cuatro equivalencias no necesita tercero excluido. -/
theorem TA_COR_00014_four_completeness_formulations_positive
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    (HasSupremumPropertyPositive F le ↔ HasInfimumPropertyPositive F le) ∧
    (HasSupremumPropertyPositive F le ↔ HasSeparationPropertyPositive F le) ∧
    (HasSupremumPropertyPositive F le ↔ HasClosedIntervalIntersectionPositive F le) :=
  ⟨⟨infimum_from_supremum_positive h, supremum_from_infimum_positive h⟩,
    TA_THM_00038_supremum_iff_separation_positive F le,
    TA_THM_00039_supremum_iff_intersection_positive F le⟩

private theorem infimum_iff_positive (em : ∀ p : Prop, p ∨ ¬p) :
    HasInfimumProperty F le ↔ HasInfimumPropertyPositive F le := by
  constructor
  · intro h A hA ha hb
    exact h A hA (inhabited_implies_ne_empty ha) hb
  · intro h A hA ha hb
    exact h A hA (ne_empty_implies_inhabited em ha) hb

/-- TA-COR-00014 en las formulaciones por no vaciedad del manuscrito. -/
theorem TA_COR_00014_four_completeness_formulations
    (em : ∀ p : Prop, p ∨ ¬p)
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    (HasSupremumProperty F le ↔ HasInfimumProperty F le) ∧
    (HasSupremumProperty F le ↔ HasSeparationProperty F le) ∧
    (HasSupremumProperty F le ↔ HasClosedIntervalIntersectionProperty F le) := by
  refine ⟨⟨?_, ?_⟩, TA_THM_00038_supremum_iff_separation em F le,
    TA_THM_00039_supremum_iff_intersection em F le⟩
  · intro hs A hA ha hb
    exact TA_PRO_00076_infimum_from_supremum_manual em F zero one A
      add mul le ⟨h, hs⟩ hA ha hb
  · intro hi
    exact (supremum_iff_positive em F le).mpr
      (supremum_from_infimum_positive h ((infimum_iff_positive em).mp hi))

end TratadoAnalisis.AbstractCompleteness.Equivalences
