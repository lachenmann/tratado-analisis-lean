import TratadoAnalisis.Integers.Algebra
import TratadoAnalisis.Foundations.RelationalFunctions

/-!
# Opuesto, sustracción y ecuación aditiva

Las operaciones se expresan sobre el cociente conjuntista existente.
Para la ecuación aditiva se usan las leyes del grupo ya demostradas.
-/

namespace TratadoAnalisis.Integers.Chapter02Arithmetic

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions

/-- §2.4.3: el opuesto intercambia las coordenadas de cualquier representante. -/
theorem intNeg_class_swap {a b : ZFSet.{u}} (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) :
    IntNeg (intClass (ZFSet.pair a b)) (intClass (ZFSet.pair b a)) := by
  have hab := intClass_mem_integersTA (mem_intDomain_iff.mpr ⟨a, b, ha, hb, rfl⟩)
  have hba := intClass_mem_integersTA (mem_intDomain_iff.mpr ⟨b, a, hb, ha, rfl⟩)
  exact mem_intNegGraph.mpr ⟨hab, hba, a, b, ha, hb, rfl, rfl⟩

/-- La fórmula sobre representantes determina un único triple funcional. -/
theorem intNegTriple_exists_unique :
    ∃! f : ZFSet.{u}, IsFunctionTriple integersTA integersTA f ∧
      ∀ a ∈ omegaTA, ∀ b ∈ omegaTA,
        FunctionValue integersTA integersTA f
          (intClass (ZFSet.pair a b)) (intClass (ZFSet.pair b a)) := by
  let g : ZFSet.{u} := functionTriple integersTA integersTA intNegGraph
  have hg : IsFunctionTriple integersTA integersTA g :=
    ⟨intNegGraph, rfl, intNegGraph_isFunc⟩
  have hVal : ∀ a ∈ omegaTA, ∀ b ∈ omegaTA,
      FunctionValue integersTA integersTA g
        (intClass (ZFSet.pair a b)) (intClass (ZFSet.pair b a)) :=
    fun _ ha _ hb => (functionValue_iff_graph (G := intNegGraph) rfl).mpr
      (intNeg_class_swap ha hb)
  refine ⟨g, ⟨hg, hVal⟩, ?_⟩
  intro f hf
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf.1
  have hgM := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  apply (function_eq_iff_values hfM hgM).mpr
  intro x hx y z hy hz
  obtain ⟨p, hp, rfl⟩ := mem_integersTA_iff.mp hx
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_intDomain_iff.mp hp
  exact (functionValue_unique hfM hx hy (hf.2 a ha b hb)).trans
    (functionValue_unique hgM hx (hVal a ha b hb) hz)

private theorem add_exists {x y : ZFSet.{u}} (hx : x ∈ integersTA) (hy : y ∈ integersTA) :
    ∃ z ∈ integersTA, IntAdd x y z := by
  obtain ⟨z, hz, _⟩ := intAddGraph_isFunc.2 (ZFSet.pair x y)
    (mem_cartesianProductFoundational.mpr ⟨hx, hy⟩)
  exact ⟨z, hz.1, hz.2⟩

private theorem add_comm_value {x y z : ZFSet.{u}}
    (hx : x ∈ integersTA) (hy : y ∈ integersTA) (h : IntAdd x y z) :
    IntAdd y x z := by
  obtain ⟨w, _, hw⟩ := add_exists hy hx
  rw [intAdd_comm hx hy h hw]
  exact hw

/-- §2.4.5: restar es sumar el opuesto. -/
def IntSub (x y z : ZFSet.{u}) : Prop :=
  ∃ ny : ZFSet.{u}, IntNeg y ny ∧ IntAdd x ny z

/-- Grafo de la sustracción en el producto de enteros. -/
def intSubGraph : ZFSet.{u} :=
  relationGraph (cartesianProductFoundational integersTA integersTA) integersTA
    (fun p z => ∃ x y : ZFSet.{u}, p = ZFSet.pair x y ∧ IntSub x y z)

theorem mem_intSubGraph_iff {x y z : ZFSet.{u}} :
    ZFSet.pair (ZFSet.pair x y) z ∈ intSubGraph ↔
      x ∈ integersTA ∧ y ∈ integersTA ∧ z ∈ integersTA ∧ IntSub x y z := by
  unfold intSubGraph
  rw [mem_relationGraph_iff, mem_cartesianProductFoundational]
  constructor
  · rintro ⟨⟨hx, hy⟩, hz, x', y', he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    exact ⟨hx, hy, hz, h⟩
  · rintro ⟨hx, hy, hz, h⟩
    exact ⟨⟨hx, hy⟩, hz, x, y, rfl, h⟩

theorem intSubGraph_isFunc :
    IsFuncFoundational (cartesianProductFoundational (integersTA : ZFSet.{u}) integersTA)
      integersTA intSubGraph := by
  unfold intSubGraph
  apply relationGraph_isFunc
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_cartesianProductFoundational_iff.mp hp
  obtain ⟨ny, hny, _⟩ := intNegGraph_isFunc.2 y hy
  obtain ⟨z, hz, hAdd⟩ := add_exists hx hny.1
  refine ⟨z, ⟨hz, x, y, rfl, ny, hny.2, hAdd⟩, ?_⟩
  rintro z' ⟨_, x', y', he, ny', hn', ha'⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
  have heNy := IntNeg_unique hy hn' hny.2
  subst ny'
  exact IntAdd_unique hx hny.1 ha' hAdd

/-- §2.4.6: las dos ecuaciones se corresponden para todos los valores tipados. -/
theorem intSub_iff_add {x y z : ZFSet.{u}}
    (hx : x ∈ integersTA) (hy : y ∈ integersTA) (hz : z ∈ integersTA) :
    IntSub z x y ↔ IntAdd x y z := by
  constructor
  · rintro ⟨nx, hnx, hzy⟩
    have hn := funcFoundational_value_mem intNegGraph_isFunc hnx
    obtain ⟨s, _, hys⟩ := add_exists hy hx
    obtain ⟨t, ht, hnt⟩ := add_exists hn hx
    obtain ⟨w, _, hzw⟩ := add_exists hz ht
    have ht0 := intAdd_neg_left hx hnx hnt
    have hwz : w = z := intAdd_zero_right hz (ht0 ▸ hzw)
    have hsz := (intAdd_assoc hz hn hx hzy hys hnt hzw).trans hwz
    exact add_comm_value hy hx (hsz ▸ hys)
  · intro h
    obtain ⟨nx, hnx, _⟩ := intNegGraph_isFunc.2 x hx
    have hReverse := add_comm_value hx hy h
    obtain ⟨s, _, hzs⟩ := add_exists hz hnx.1
    obtain ⟨t, ht, hxt⟩ := add_exists hx hnx.1
    obtain ⟨w, _, hyw⟩ := add_exists hy ht
    have ht0 := intAdd_neg_right hx hnx.2 hxt
    have hwy : w = y := intAdd_zero_right hy (ht0 ▸ hyw)
    have hsy := (intAdd_assoc hy hx hnx.1 hReverse hzs hxt hyw).trans hwy
    exact ⟨nx, hnx.2, hsy ▸ hzs⟩

/-- §2.4.6: la fórmula de la solución se verifica en el grafo de la sustracción. -/
theorem intAdd_equation_solution {x y z : ZFSet.{u}}
    (hx : x ∈ integersTA) (hy : y ∈ integersTA) (hz : z ∈ integersTA) :
    IntAdd x y z ↔ ZFSet.pair (ZFSet.pair z x) y ∈ intSubGraph := by
  exact (intSub_iff_add hx hy hz).symm.trans
    ⟨fun h => mem_intSubGraph_iff.mpr ⟨hz, hx, hy, h⟩,
      fun h => (mem_intSubGraph_iff.mp h).2.2.2⟩

/-- La unicidad se cuantifica sobre todas las soluciones de la ecuación. -/
theorem intAdd_equation_exists_unique {x z : ZFSet.{u}}
    (hx : x ∈ integersTA) (hz : z ∈ integersTA) :
    ∃! y : ZFSet.{u}, y ∈ integersTA ∧ IntAdd x y z := by
  obtain ⟨y, hy, hu⟩ := intSubGraph_isFunc.2 (ZFSet.pair z x)
    (mem_cartesianProductFoundational.mpr ⟨hz, hx⟩)
  refine ⟨y, ⟨hy.1, (intAdd_equation_solution hx hy.1 hz).mpr hy.2⟩, ?_⟩
  intro y' hy'
  exact hu y' ⟨hy'.1, (intAdd_equation_solution hx hy'.1 hz).mp hy'.2⟩

end TratadoAnalisis.Integers.Chapter02Arithmetic
