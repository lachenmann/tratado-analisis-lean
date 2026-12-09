import TratadoAnalisis.Abstract.CompletenessFourWays

/-! Cotejo de los dos enunciados de TA-COR-00014 y del paso de ínfimo a supremo. -/

universe u

open TratadoAnalisis.AbstractCompleteness.Equivalences
open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

/- Los cuantificadores y la no vaciedad de la propiedad del ínfimo
   son los del corolario editorial. -/
example (em : ∀ p : Prop, p ∨ ¬p)
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    (HasSupremumProperty F le ↔
      (∀ A : ZFSet.{u}, A ⊆ F → A ≠ ∅ →
        (∃ b : ZFSet.{u}, IsLowerBound F A le b) → ∃ t : ZFSet.{u}, IsInfimum F A le t)) ∧
    (HasSupremumProperty F le ↔ HasSeparationProperty F le) ∧
    (HasSupremumProperty F le ↔ HasClosedIntervalIntersectionProperty F le) :=
  TA_COR_00014_four_completeness_formulations em h

/- Las cuatro condiciones positivas se enlazan sin parámetro em. -/
example (h : IsOrderedFieldFoundational F zero one add mul le) :
    (HasSupremumPropertyPositive F le ↔ HasInfimumPropertyPositive F le) ∧
    (HasSupremumPropertyPositive F le ↔ HasSeparationPropertyPositive F le) ∧
    (HasSupremumPropertyPositive F le ↔ HasClosedIntervalIntersectionPositive F le) :=
  TA_COR_00014_four_completeness_formulations_positive h

/- Se puede obtener el supremo de un conjunto habitado directamente
   de la propiedad del ínfimo, sin suponer de antemano completitud por supremos. -/
example (h : IsOrderedFieldFoundational F zero one add mul le)
    (hi : HasInfimumPropertyPositive F le)
    {A a b : ZFSet.{u}} (hA : A ⊆ F) (ha : a ∈ A) (hb : IsUpperBound F A le b) :
    ∃ s : ZFSet.{u}, IsSupremum F A le s :=
  supremum_from_infimum_positive h hi A hA ⟨a, ha⟩ ⟨b, hb⟩

/- En particular, se recupera la equivalencia entre las condiciones 2 y 4. -/
example (em : ∀ p : Prop, p ∨ ¬p)
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    HasInfimumProperty F le ↔ HasClosedIntervalIntersectionProperty F le :=
  let hs := TA_COR_00014_four_completeness_formulations em h
  hs.1.symm.trans hs.2.2

#print axioms HasInfimumProperty
#print axioms HasInfimumPropertyPositive
#print axioms supremum_from_infimum_positive
#print axioms infimum_from_supremum_positive
#print axioms TA_COR_00014_four_completeness_formulations_positive
#print axioms TA_COR_00014_four_completeness_formulations
