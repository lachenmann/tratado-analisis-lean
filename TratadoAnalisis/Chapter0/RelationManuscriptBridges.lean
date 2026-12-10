import TratadoAnalisis.Foundations.QuotientPartition
import TratadoAnalisis.Foundations.SetRelations

/-!
Puentes para §§0.4–5. Los productos de §§0.3–4 y las dos
presentaciones del cociente se comparan por pertenencia y extensionalidad.
-/

namespace TratadoAnalisis.Chapter0.RelationManuscriptBridges

universe u

open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational pairAmbient)
open TratadoAnalisis.Foundations.BinaryQuotient (classOf quotientSet)

/-- El producto caracterizado en §0.3 es el que acota las relaciones
de §0.4. Se despliegan las dos separaciones en el mismo ambiente. -/
theorem cartesianProductFoundational_eq_prod (A B : ZFSet.{u}) :
    cartesianProductFoundational A B = ZFSet.prod A B := by
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    obtain ⟨hP, a, ha, b, hb, he⟩ := ZFSet.mem_sep.mp hp
    show p ∈ ZFSet.pairSep (fun _ _ => True) A B
    exact ZFSet.mem_sep.mpr ⟨hP, a, ha, b, hb, he, True.intro⟩
  · intro hp
    have hp' : p ∈ ZFSet.pairSep (fun _ _ => True) A B := hp
    obtain ⟨hP, a, ha, b, hb, he, _⟩ := ZFSet.mem_sep.mp hp'
    exact ZFSet.mem_sep.mpr ⟨hP, a, ha, b, hb, he⟩

/-- §§0.5.7–8: la fórmula canónica en la potencia determina un
único conjunto. La construcción no necesita una familia de representantes. -/
theorem quotientSet_exists_unique_by_formula (A : ZFSet.{u})
    (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    ∃! Q : ZFSet.{u}, ∀ C : ZFSet.{u},
      C ∈ Q ↔ C ∈ ZFSet.powerset A ∧ ∃ a ∈ A, C = classOf A R a := by
  have hQ : ∀ C : ZFSet.{u}, C ∈ quotientSet A R ↔
      C ∈ ZFSet.powerset A ∧ ∃ a ∈ A, C = classOf A R a :=
    fun _ => ZFSet.mem_sep
  refine ⟨quotientSet A R, hQ, ?_⟩
  intro Q h
  apply ZFSet.ext
  intro C
  exact (h C).trans (hQ C).symm

end TratadoAnalisis.Chapter0.RelationManuscriptBridges
