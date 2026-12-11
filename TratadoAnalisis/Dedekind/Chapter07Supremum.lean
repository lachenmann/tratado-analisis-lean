import TratadoAnalisis.Abstract.CompletenessEquivalences
import TratadoAnalisis.Chapter7_0010.I03EditorialBridges0010
import TratadoAnalisis.Foundations.RelationalFunctions

/-! La función conjuntista del supremo de Dedekind de §7.4. -/

namespace TratadoAnalisis.Dedekind.Chapter07Supremum

universe u

open TratadoAnalisis.AbstractCompleteness.Equivalences
open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Chapter7_0010
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.Order (dedLE_antisymm)
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Rationals.Construction (rationalsTA)

/-- Dominio editorial por Separación en la potencia del portador de Dedekind. -/
def dedSupDomain : ZFSet.{u} :=
  ZFSet.sep (fun A => A ≠ ∅ ∧ ∃ b, IsUpperBound dedekindCutsTA A DedLE b)
    (ZFSet.powerset dedekindCutsTA)

theorem mem_dedSupDomain_iff {A : ZFSet.{u}} :
    A ∈ dedSupDomain ↔
      A ⊆ dedekindCutsTA ∧ A ≠ ∅ ∧ ∃ b, IsUpperBound dedekindCutsTA A DedLE b := by
  unfold dedSupDomain
  rw [ZFSet.mem_sep, ZFSet.mem_powerset]

/-- Se requiere tercero excluido para extraer un miembro a partir de `A ≠ ∅`. -/
theorem mem_dedSupDomain_iff_inhabited (em : ∀ p : Prop, p ∨ ¬p) {A : ZFSet.{u}} :
    A ∈ dedSupDomain ↔
      A ⊆ dedekindCutsTA ∧ (∃ a, a ∈ A) ∧ ∃ b, IsUpperBound dedekindCutsTA A DedLE b := by
  constructor
  · intro hA
    obtain ⟨hfamily, hne, hbound⟩ := mem_dedSupDomain_iff.mp hA
    exact ⟨hfamily, ne_empty_implies_inhabited em hne, hbound⟩
  · rintro ⟨hfamily, hinh, hbound⟩
    exact mem_dedSupDomain_iff.mpr ⟨hfamily, inhabited_implies_ne_empty hinh, hbound⟩

/-- La no vaciedad se preserva sin extraer un miembro. Si la unión fuera vacía,
    cada cortadura de la familia sería vacía y la familia misma sería vacía. -/
theorem dedSupUnion_mem_cuts {A : ZFSet.{u}} (hA : A ∈ dedSupDomain) :
    ZFSet.sUnion A ∈ dedekindCutsTA := by
  obtain ⟨hfamily, hne, b, hbound⟩ := mem_dedSupDomain_iff.mp hA
  have hb := TA_PRO_00079_mem_dedekindCuts_iff.mp hbound.1
  apply TA_PRO_00079_mem_dedekindCuts_iff.mpr
  refine ⟨TA_DEF_00104_union_subset_rationals_0010 A hfamily, ?_, ?_, ?_, ?_⟩
  · intro hzero
    apply hne
    apply (ZFSet.eq_empty A).mpr
    intro a ha
    have hcut := TA_PRO_00079_mem_dedekindCuts_iff.mp (hfamily ha)
    apply hcut.2.1
    apply (ZFSet.eq_empty a).mpr
    intro q hq
    have hqUnion : q ∈ ZFSet.sUnion A := ZFSet.mem_sUnion.mpr ⟨a, ha, hq⟩
    rw [hzero] at hqUnion
    exact ZFSet.notMem_empty q hqUnion
  · intro hwhole
    apply hb.2.2.1
    refine TA_THM_00001_zfset_eq_iff_subset.mpr ⟨hb.1, ?_⟩
    intro q hq
    rw [← hwhole] at hq
    obtain ⟨a, ha, hqa⟩ := ZFSet.mem_sUnion.mp hq
    exact (hbound.2 a ha).2.2 hqa
  · intro q hq r hr hlt
    obtain ⟨a, ha, hqa⟩ := ZFSet.mem_sUnion.mp hq
    have hcut := TA_PRO_00079_mem_dedekindCuts_iff.mp (hfamily ha)
    exact ZFSet.mem_sUnion.mpr ⟨a, ha, hcut.2.2.2.1 q hqa r hr hlt⟩
  · intro q hq
    obtain ⟨a, ha, hqa⟩ := ZFSet.mem_sUnion.mp hq
    have hcut := TA_PRO_00079_mem_dedekindCuts_iff.mp (hfamily ha)
    obtain ⟨r, hra, hlt⟩ := hcut.2.2.2.2 q hqa
    exact ⟨r, ZFSet.mem_sUnion.mpr ⟨a, ha, hra⟩, hlt⟩

theorem dedSupUnion_isSupremum {A : ZFSet.{u}} (hA : A ∈ dedSupDomain) :
    IsSupremum dedekindCutsTA A DedLE (ZFSet.sUnion A) := by
  have hfamily := (mem_dedSupDomain_iff.mp hA).1
  have hU := dedSupUnion_mem_cuts hA
  refine ⟨(TA_PRO_00104_upper_iff_subset_0010 A _ hfamily hU).mpr ?_, ?_⟩
  · intro a ha q hq
    exact ZFSet.mem_sUnion.mpr ⟨a, ha, hq⟩
  · intro b hb
    refine ⟨hU, hb.1, ?_⟩
    intro q hq
    obtain ⟨a, ha, hqa⟩ := ZFSet.mem_sUnion.mp hq
    exact (hb.2 a ha).2.2 hqa

/-- Grafo de la unión restringido al dominio de familias admisibles. -/
def dedSupGraph : ZFSet.{u} :=
  mapGraph dedSupDomain dedekindCutsTA ZFSet.sUnion

/-- El supremo como triple conjuntista. -/
def dedSupFunction : ZFSet.{u} :=
  functionTriple dedSupDomain dedekindCutsTA dedSupGraph

theorem dedSupFunction_isTriple :
    IsFunctionTriple (dedSupDomain : ZFSet.{u}) dedekindCutsTA dedSupFunction :=
  TA_DEF_00018_functionTriple_iff.mpr (mapGraph_isFunc fun _ hA => dedSupUnion_mem_cuts hA)

theorem dedSupFunction_value_iff_union {A s : ZFSet.{u}} :
    FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A s ↔
      A ∈ dedSupDomain ∧ s = ZFSet.sUnion A := by
  have htriple : (dedSupFunction : ZFSet.{u}) =
      functionTriple dedSupDomain dedekindCutsTA dedSupGraph := rfl
  rw [functionValue_iff_graph htriple]
  change ZFSet.pair A s ∈ mapGraph dedSupDomain dedekindCutsTA ZFSet.sUnion ↔ _
  rw [mem_mapGraph_iff]
  constructor
  · rintro ⟨hA, _, hs⟩
    exact ⟨hA, hs⟩
  · rintro ⟨hA, rfl⟩
    exact ⟨hA, dedSupUnion_mem_cuts hA, rfl⟩

theorem dedSupFunction_value_iff_supremum {A s : ZFSet.{u}} :
    FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A s ↔
      A ∈ dedSupDomain ∧ IsSupremum dedekindCutsTA A DedLE s := by
  rw [dedSupFunction_value_iff_union]
  constructor
  · rintro ⟨hA, rfl⟩
    exact ⟨hA, dedSupUnion_isSupremum hA⟩
  · rintro ⟨hA, hs⟩
    have hU := dedSupUnion_isSupremum hA
    exact ⟨hA, dedLE_antisymm (hs.2 _ hU.1) (hU.2 _ hs.1)⟩

/-- Un testigo de pertenencia a la familia permite evaluar el mismo triple. -/
theorem dedSupFunction_value_of_inhabited {A : ZFSet.{u}} (hfamily : A ⊆ dedekindCutsTA)
    (hinh : ∃ a, a ∈ A) (hbound : ∃ b, IsUpperBound dedekindCutsTA A DedLE b) :
    FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A (ZFSet.sUnion A) :=
  dedSupFunction_value_iff_union.mpr
    ⟨mem_dedSupDomain_iff.mpr ⟨hfamily, inhabited_implies_ne_empty hinh, hbound⟩, rfl⟩

end TratadoAnalisis.Dedekind.Chapter07Supremum
