import TratadoAnalisis.Abstract.Chapter04Field
import TratadoAnalisis.Abstract.AbsoluteValue
import TratadoAnalisis.Abstract.AddOrderReflection0008
import TratadoAnalisis.Abstract.ArchimedeanEditorialBridge0008
import TratadoAnalisis.Abstract.CompletenessEquivalences

/-! Intervalos acotados de un cuerpo ordenado y pertenencia a intervalos centrados. -/

namespace TratadoAnalisis.AbstractCompleteness.Chapter04Intervals

universe u

open TratadoAnalisis.AbstractCompleteness.AbsoluteValue
open TratadoAnalisis.AbstractCompleteness.Chapter04Field
open TratadoAnalisis.AbstractCompleteness.Equivalences
open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

/-- §4.3.1. Los intervalos se forman por separación, con extremos en cualquier orden. -/
def closedInterval (F : ZFSet.{u}) (le : ZFSet.{u} → ZFSet.{u} → Prop)
    (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => le a x ∧ le x b) F

def openInterval (F : ZFSet.{u}) (le : ZFSet.{u} → ZFSet.{u} → Prop)
    (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => StrictFromLeManual le a x ∧ StrictFromLeManual le x b) F

def leftClosedInterval (F : ZFSet.{u}) (le : ZFSet.{u} → ZFSet.{u} → Prop)
    (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => le a x ∧ StrictFromLeManual le x b) F

def rightClosedInterval (F : ZFSet.{u}) (le : ZFSet.{u} → ZFSet.{u} → Prop)
    (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => StrictFromLeManual le a x ∧ le x b) F

theorem mem_closedInterval_iff {a b x : ZFSet.{u}} :
    x ∈ closedInterval F le a b ↔ x ∈ F ∧ le a x ∧ le x b :=
  ZFSet.mem_sep

theorem mem_openInterval_iff {a b x : ZFSet.{u}} :
    x ∈ openInterval F le a b ↔
      x ∈ F ∧ StrictFromLeManual le a x ∧ StrictFromLeManual le x b :=
  ZFSet.mem_sep

theorem mem_leftClosedInterval_iff {a b x : ZFSet.{u}} :
    x ∈ leftClosedInterval F le a b ↔ x ∈ F ∧ le a x ∧ StrictFromLeManual le x b :=
  ZFSet.mem_sep

theorem mem_rightClosedInterval_iff {a b x : ZFSet.{u}} :
    x ∈ rightClosedInterval F le a b ↔ x ∈ F ∧ StrictFromLeManual le a x ∧ le x b :=
  ZFSet.mem_sep

/-- §4.3.2. El extremo izquierdo es un testigo para el intervalo cerrado. -/
theorem closedInterval_inhabited_iff (h : IsTotalOrderFoundational F le)
    {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) :
    le a b ↔ ∃ x : ZFSet.{u}, x ∈ closedInterval F le a b := by
  constructor
  · intro hab
    exact ⟨a, mem_closedInterval_iff.mpr ⟨ha, h.1 a ha, hab⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hxF, hax, hxb⟩ := mem_closedInterval_iff.mp hx
    exact h.2.2.1 a x b ha hxF hb hax hxb

/-- §4.3.2. La densidad del orden da un testigo interior. -/
theorem openInterval_inhabited_iff (h : IsOrderedFieldFoundational F zero one add mul le)
    {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) :
    StrictFromLeManual le a b ↔ ∃ x : ZFSet.{u}, x ∈ openInterval F le a b := by
  constructor
  · intro hab
    obtain ⟨x, hx, hax, hxb⟩ := orderedField_dense h ha hb hab
    exact ⟨x, mem_openInterval_iff.mpr ⟨hx, hax, hxb⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hxF, hax, hxb⟩ := mem_openInterval_iff.mp hx
    refine ⟨h.2.1.2.2.1 a x b ha hxF hb hax.1 hxb.1, ?_⟩
    intro he
    have hxa : le x a := he.symm ▸ hxb.1
    exact hax.2 (h.2.1.2.1 a x ha hxF hax.1 hxa)

/-- §4.3.2. El tercero excluido se usa para pasar de no vaciedad a un testigo. -/
theorem closedInterval_ne_empty_iff (em : ∀ p : Prop, p ∨ ¬p)
    (h : IsTotalOrderFoundational F le) {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) :
    closedInterval F le a b ≠ ∅ ↔ le a b :=
  ⟨fun hn => (closedInterval_inhabited_iff h ha hb).mpr (ne_empty_implies_inhabited em hn),
    fun hab => inhabited_implies_ne_empty ((closedInterval_inhabited_iff h ha hb).mp hab)⟩

theorem openInterval_ne_empty_iff (em : ∀ p : Prop, p ∨ ¬p)
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) :
    openInterval F le a b ≠ ∅ ↔ StrictFromLeManual le a b :=
  ⟨fun hn => (openInterval_inhabited_iff h ha hb).mpr (ne_empty_implies_inhabited em hn),
    fun hab => inhabited_implies_ne_empty ((openInterval_inhabited_iff h ha hb).mp hab)⟩

/-- §4.3.3. Los valores de los grafos identifican los dos extremos y la diferencia.
    La equivalencia vale incluso sin una hipótesis de signo para el radio. -/
theorem mem_centeredInterval_iff_absolute (h : IsOrderedFieldFoundational F zero one add mul le)
    {a r nr lo hi x d ad : ZFSet.{u}}
    (ha : a ∈ F) (hlo : lo ∈ F) (hhi : hi ∈ F) (hx : x ∈ F)
    (hnr : IsAdditiveOpposite F zero add r nr)
    (hl : add a nr lo) (hu : add a r hi) (hd : add d a x)
    (habs : IsAbsoluteValue F zero add le d ad) :
    x ∈ closedInterval F le lo hi ↔ le ad r := by
  have habsData := habs
  obtain ⟨nd, hop, _, _, _, _⟩ := habsData
  have hl' := add_commutes h ha hnr.2.1 hl
  have hu' := add_commutes h ha hnr.1 hu
  rw [mem_closedInterval_iff, absolute_le_iff h habs hnr]
  constructor
  · rintro ⟨_, hlox, hxhi⟩
    exact ⟨rel_add_reflect_le_manual F zero one add mul le nr d a lo x h
        hnr.2.1 hop.1 ha hlo hx hl' hd hlox,
      rel_add_reflect_le_manual F zero one add mul le d r a x hi h
        hop.1 hnr.1 ha hx hhi hd hu' hxhi⟩
  · rintro ⟨hnd, hdr⟩
    exact ⟨hx, h.2.2.1 nr d a lo x hnr.2.1 hop.1 ha hnd hl' hd,
      h.2.2.1 d r a x hi hop.1 hnr.1 ha hdr hd hu'⟩

/-- §4.7.3. La intersección histórica usa los mismos intervalos cerrados. -/
theorem mem_closedIntervalIntersection_iff_intervals {I G H c : ZFSet.{u}} :
    c ∈ ClosedIntervalIntersection I F G H le ↔
      c ∈ F ∧ ∀ i a b : ZFSet.{u}, i ∈ I → ZFSet.pair i a ∈ G → ZFSet.pair i b ∈ H →
        c ∈ closedInterval F le a b := by
  rw [mem_closedIntervalIntersection_iff]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun i a b hi ha hb => mem_closedInterval_iff.mpr ⟨hc, h i a b hi ha hb⟩⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun i a b hi ha hb => (mem_closedInterval_iff.mp (h i a b hi ha hb)).2⟩

end TratadoAnalisis.AbstractCompleteness.Chapter04Intervals
