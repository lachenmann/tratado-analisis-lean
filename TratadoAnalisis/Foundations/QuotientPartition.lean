import TratadoAnalisis.Foundations.BinaryQuotient

/-!
# Clases de equivalencia y partición del portador

Cotejo de §0.5. Se reutilizan la clase y el cociente conjuntistas del
descenso binario. La partición se demuestra sin tercero excluido; la
formulación disyuntiva de §0.5.4 explicita ese principio como hipótesis.
-/

namespace TratadoAnalisis.Foundations.QuotientPartition

universe u

open TratadoAnalisis.Foundations.BinaryQuotient

/-- TA-DEF-00015: el manuscrito escribe la relación como x ∼ a.
La clase existente usa a ∼ x; la simetría identifica ambas fórmulas. -/
theorem TA_DEF_00015_mem_classOf_iff
    {A a x : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) :
    x ∈ classOf A R a ↔ x ∈ A ∧ R x a := by
  unfold classOf
  rw [ZFSet.mem_sep]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, hR.symm ha hx h⟩,
    fun ⟨hx, h⟩ => ⟨hx, hR.symm hx ha h⟩⟩

/-- TA-PRO-00008: la clase es un subconjunto del portador y contiene
al representante. El conjunto existe por la definición mediante Separación. -/
theorem TA_PRO_00008_classOf_subset_and_self
    {A a : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) :
    classOf A R a ⊆ A ∧ a ∈ classOf A R a :=
  ⟨fun _ hx => (ZFSet.mem_sep.mp hx).1, ZFSet.mem_sep.mpr ⟨ha, hR.refl ha⟩⟩

/-- Un testigo común basta para identificar las dos clases. -/
theorem TA_PRO_00009_classOf_eq_of_common_member
    {A a b x : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) (hb : b ∈ A)
    (hxa : x ∈ classOf A R a) (hxb : x ∈ classOf A R b) :
    classOf A R a = classOf A R b := by
  obtain ⟨hx, hra⟩ := (TA_DEF_00015_mem_classOf_iff hR ha).mp hxa
  have hrb := ((TA_DEF_00015_mem_classOf_iff hR hb).mp hxb).2
  exact (classOf_eq_iff hR ha hb).mpr (hR.trans ha hx hb (hR.symm hx ha hra) hrb)

/-- Núcleo constructivo de TA-PRO-00009: dos clases distintas son disjuntas. -/
theorem TA_PRO_00009_classOf_inter_empty_of_ne
    {A a b : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) (hb : b ∈ A)
    (hne : classOf A R a ≠ classOf A R b) :
    classOf A R a ∩ classOf A R b = ∅ := by
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨hxa, hxb⟩ := ZFSet.mem_inter.mp h
    exact (hne (TA_PRO_00009_classOf_eq_of_common_member hR ha hb hxa hxb)).elim
  · intro hx
    exact (ZFSet.notMem_empty x hx).elim

/-- TA-PRO-00009 en la forma disyuntiva, con tercero excluido explícito. -/
theorem TA_PRO_00009_classOf_eq_or_inter_empty
    {A a b : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (em : ∀ p : Prop, p ∨ ¬p)
    (hR : EquivalenceOn A R) (ha : a ∈ A) (hb : b ∈ A) :
    classOf A R a = classOf A R b ∨ classOf A R a ∩ classOf A R b = ∅ := by
  rcases em (classOf A R a = classOf A R b) with h | h
  · exact Or.inl h
  · exact Or.inr (TA_PRO_00009_classOf_inter_empty_of_ne hR ha hb h)

/-- TA-DEF-00016: bloques no vacíos, disjuntos si son distintos, y
recubrimiento del portador. No se exige que el propio portador sea habitado. -/
def IsPartition (A P : ZFSet.{u}) : Prop :=
  P ⊆ ZFSet.powerset A ∧
    (∅ : ZFSet.{u}) ∉ P ∧
    (∀ C ∈ P, ∀ D ∈ P, C ≠ D → C ∩ D = ∅) ∧
    ∀ a ∈ A, ∃ C ∈ P, a ∈ C

/-- TA-PRO-00010: el cociente se separa en la potencia del portador. -/
theorem TA_PRO_00010_quotientSet_subset (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    quotientSet A R ⊆ ZFSet.powerset A :=
  fun _ h => (ZFSet.mem_sep.mp h).1

/-- TA-THM-00003: el conjunto de todas las clases es una partición.
La prueba usa disjunción de las clases distintas, no una decisión de igualdad. -/
theorem TA_THM_00003_quotientSet_isPartition {A : ZFSet.{u}}
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hR : EquivalenceOn A R) :
    IsPartition A (quotientSet A R) := by
  refine ⟨TA_PRO_00010_quotientSet_subset A R, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha, he⟩ := mem_quotientSet_iff.mp h
    exact ZFSet.notMem_empty a (he.symm ▸ (TA_PRO_00008_classOf_subset_and_self hR ha).2)
  · intro C hC D hD hne
    obtain ⟨a, ha, rfl⟩ := mem_quotientSet_iff.mp hC
    obtain ⟨b, hb, rfl⟩ := mem_quotientSet_iff.mp hD
    exact TA_PRO_00009_classOf_inter_empty_of_ne hR ha hb hne
  · intro a ha
    exact ⟨classOf A R a, mem_quotientSet_iff.mpr ⟨a, ha, rfl⟩,
      (TA_PRO_00008_classOf_subset_and_self hR ha).2⟩

end TratadoAnalisis.Foundations.QuotientPartition
