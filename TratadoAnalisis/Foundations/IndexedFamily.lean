import TratadoAnalisis.Foundations.FunctionSpace

/-!
# Familias indexadas de conjuntos

TA-DEF-00024 (§0.6.16). Una familia conjuntista es un triple funcional
cuyo dominio es el conjunto de índices. Para una familia de subconjuntos
de U, la unión es la unión del rango del grafo y la intersección se
separa dentro de U, incluso cuando no hay índices.
-/

namespace TratadoAnalisis.Foundations.IndexedFamily

universe u

open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple

/-- Una familia de elementos de X es una función conjuntista de I en X. -/
abbrev IsIndexedFamily (I X f : ZFSet.{u}) : Prop :=
  IsFunctionTriple I X f

/-- Una familia de subconjuntos de U toma valores en la potencia de U. -/
abbrev IsIndexedSetFamily (I U f : ZFSet.{u}) : Prop :=
  IsIndexedFamily I (ZFSet.powerset U) f

/-- Un valor de la familia de conjuntos es un único subconjunto de U. -/
theorem indexedSetFamily_value_exists_unique {I U f i : ZFSet.{u}}
    (hf : IsIndexedSetFamily I U f) (hi : i ∈ I) :
    ∃! S : ZFSet.{u}, S ⊆ U ∧ FunctionValue I (ZFSet.powerset U) f i S := by
  obtain ⟨S, ⟨hS, hv⟩, hu⟩ :=
    functionValue_exists_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hf) hi
  exact ⟨S, ⟨ZFSet.mem_powerset.mp hS, hv⟩,
    fun T hT => hu T ⟨ZFSet.mem_powerset.mpr hT.1, hT.2⟩⟩

/-- El rango de la familia, separado dentro de su codominio. -/
def indexedFamilyRange (I X f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ i ∈ I, FunctionValue I X f i x) X

theorem mem_indexedFamilyRange_iff {I X f x : ZFSet.{u}}
    (hf : IsIndexedFamily I X f) :
    x ∈ indexedFamilyRange I X f ↔ ∃ i ∈ I, FunctionValue I X f i x := by
  constructor
  · intro hx
    exact (ZFSet.mem_sep.mp hx).2
  · rintro ⟨i, hi, hv⟩
    exact ZFSet.mem_sep.mpr
      ⟨functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hf) hv, i, hi, hv⟩

/-- El rango es exactamente la segunda proyección de los pares del grafo. -/
theorem mem_indexedFamilyRange_graph_iff {I X f G x : ZFSet.{u}}
    (hf : IsIndexedFamily I X f) (hG : f = functionTriple I X G) :
    x ∈ indexedFamilyRange I X f ↔ ∃ i : ZFSet.{u}, ZFSet.pair i x ∈ G := by
  rw [mem_indexedFamilyRange_iff hf]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, (functionValue_iff_graph hG).mp hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨H, hH, hfunc⟩ := hf
    have hiH : ZFSet.pair i x ∈ H := by rw [functionTriple_graph_unique hH hG]; exact hi
    obtain ⟨j, hj, y, _, he⟩ := hfunc.1 _ hiH
    have hij := (ZFSet.pair_injective he).1
    exact ⟨i, hij.symm ▸ hj, (functionValue_iff_graph hG).mpr hi⟩

/-- TA-DEF-00024: unión de los subconjuntos en el rango del grafo. -/
def indexedUnion (I U f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (indexedFamilyRange I (ZFSet.powerset U) f)

/-- TA-DEF-00024: intersección relativa al conjunto ambiente U. -/
def indexedInter (I U f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∀ i ∈ I, ∀ S : ZFSet.{u},
    FunctionValue I (ZFSet.powerset U) f i S → x ∈ S) U

theorem mem_indexedUnion_iff {I U f x : ZFSet.{u}}
    (hf : IsIndexedSetFamily I U f) :
    x ∈ indexedUnion I U f ↔
      ∃ i ∈ I, ∃ S : ZFSet.{u}, FunctionValue I (ZFSet.powerset U) f i S ∧ x ∈ S := by
  unfold indexedUnion
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨S, hS, hx⟩
    obtain ⟨i, hi, hv⟩ := (mem_indexedFamilyRange_iff hf).mp hS
    exact ⟨i, hi, S, hv, hx⟩
  · rintro ⟨i, hi, S, hv, hx⟩
    exact ⟨S, (mem_indexedFamilyRange_iff hf).mpr ⟨i, hi, hv⟩, hx⟩

theorem mem_indexedInter_iff {I U f x : ZFSet.{u}} :
    x ∈ indexedInter I U f ↔
      x ∈ U ∧ ∀ i ∈ I, ∀ S : ZFSet.{u}, FunctionValue I (ZFSet.powerset U) f i S → x ∈ S :=
  ZFSet.mem_sep

theorem indexedUnion_subset {I U f : ZFSet.{u}} (hf : IsIndexedSetFamily I U f) :
    indexedUnion I U f ⊆ U := by
  intro x hx
  obtain ⟨i, _, S, hv, hmem⟩ := (mem_indexedUnion_iff hf).mp hx
  exact (ZFSet.mem_powerset.mp
    (functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hf) hv)) hmem

theorem indexedFamily_empty (U f : ZFSet.{u}) :
    indexedUnion ∅ U f = ∅ ∧ indexedInter ∅ U f = U := by
  constructor
  · apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨S, hS, _⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨i, hi, _⟩ := (ZFSet.mem_sep.mp hS).2
      exact (ZFSet.notMem_empty i hi).elim
    · intro hx
      exact (ZFSet.notMem_empty x hx).elim
  · apply ZFSet.ext
    intro x
    exact ⟨fun hx => (mem_indexedInter_iff.mp hx).1, fun hx =>
      mem_indexedInter_iff.mpr ⟨hx, fun i hi _ _ => (ZFSet.notMem_empty i hi).elim⟩⟩

end TratadoAnalisis.Foundations.IndexedFamily
