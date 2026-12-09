import TratadoAnalisis.Foundations.UniqueRuleFunction

/-!
# Recursión con dependencia del índice

TA-COR-00139 (Corolario 1.3.9). Se aplica la recursión ordinaria al
estado ampliado (n, x). La primera coordenada es n por inducción;
la segunda se proyecta mediante la regla unívoca TA-PRO-00427.
-/

namespace TratadoAnalisis.Naturals.Recursion

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions

/-- Las ecuaciones f(0) = x₀ y f(S(n)) = h(n, f(n)) en la representación por triples. -/
def IsIndexedRecursive (X x₀ h f : ZFSet.{u}) : Prop :=
  IsFunctionTriple omegaTA X f ∧
  FunctionValue omegaTA X f (∅ : ZFSet.{u}) x₀ ∧
  ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x y : ZFSet.{u},
    FunctionValue omegaTA X f n x →
    FunctionValue (cartesianProductFoundational omegaTA X) X h (ZFSet.pair n x) y →
    FunctionValue omegaTA X f (succ n) y

/-- La recursión con índice determina una única función conjuntista N → X. -/
theorem TA_COR_00139_indexed_recursion
    {X x₀ h : ZFSet.{u}} (hx₀ : x₀ ∈ X)
    (hh : IsFunctionTriple (cartesianProductFoundational omegaTA X) X h) :
    ∃! f : ZFSet.{u}, IsIndexedRecursive X x₀ h f := by
  let S := cartesianProductFoundational omegaTA X
  have hz : (∅ : ZFSet.{u}) ∈ omegaTA := omegaTA_isInductive.1
  have hhMem : h ∈ functionSpace S X := TA_PRO_00014_mem_functionSpace_iff.mpr hh

  -- El grafo del paso ampliado envía (n,x) a (S(n),h(n,x)).
  let step : ZFSet.{u} → ZFSet.{u} → Prop := fun p q =>
    ∃ n x y : ZFSet.{u}, p = ZFSet.pair n x ∧
      q = ZFSet.pair (succ n) y ∧ FunctionValue S X h p y
  have hStep : ∀ p : ZFSet.{u}, p ∈ S → ∃! q : ZFSet.{u}, q ∈ S ∧ step p q := by
    intro p hp
    have hp' := hp
    change p ∈ cartesianProductFoundational omegaTA X at hp'
    obtain ⟨n, hn, x, _, rfl⟩ := (ZFSet.mem_sep.mp hp').2
    obtain ⟨y, ⟨hy, hval⟩, huni⟩ := functionValue_exists_unique hhMem hp
    refine ⟨ZFSet.pair (succ n) y, ⟨mem_cartesianProductFoundational.mpr
      ⟨TA_PRO_00022_succ_closed hn, hy⟩, n, x, y, rfl, rfl, hval⟩, ?_⟩
    intro q hq
    obtain ⟨m, z, w, he, hq, hw⟩ := hq.2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    rw [hq, huni w ⟨functionValue_mem hhMem hw, hw⟩]

  -- La recursión ordinaria produce la sucesión de estados.
  have hInit : ZFSet.pair (∅ : ZFSet.{u}) x₀ ∈ S :=
    mem_cartesianProductFoundational.mpr ⟨hz, hx₀⟩
  obtain ⟨uGraph, ⟨huFunc, huZero, huStep⟩, _⟩ :=
    TA_THM_00013_global_recursion hInit (relationGraph_isFunc hStep)
  let projection : ZFSet.{u} → ZFSet.{u} → Prop := fun n x =>
    ZFSet.pair n (ZFSet.pair n x) ∈ uGraph
  have projectionStep {n x y : ZFSet.{u}} (hn : n ∈ omegaTA)
      (hx : projection n x) (hy : FunctionValue S X h (ZFSet.pair n x) y) :
      projection (succ n) y := by
    have hnx : ZFSet.pair n x ∈ S := funcFoundational_value_mem huFunc hx
    have hsy : ZFSet.pair (succ n) y ∈ S := mem_cartesianProductFoundational.mpr
      ⟨TA_PRO_00022_succ_closed hn, functionValue_mem hhMem hy⟩
    exact huStep n (ZFSet.pair n x) (ZFSet.pair (succ n) y) hn hx
      (mem_relationGraph_iff.mpr ⟨hnx, hsy, n, x, y, rfl, rfl, hy⟩)

  -- La primera coordenada registra el índice. La segunda queda determinada.
  have projectionExists : ∀ n : ZFSet.{u}, n ∈ omegaTA →
      ∃ x : ZFSet.{u}, x ∈ X ∧ projection n x :=
    TA_THM_00008_induction (fun n => ∃ x : ZFSet.{u}, x ∈ X ∧ projection n x)
      ⟨x₀, hx₀, huZero⟩ (by
        intro n hn ih
        obtain ⟨x, hxX, hx⟩ := ih
        have hnx : ZFSet.pair n x ∈ S := mem_cartesianProductFoundational.mpr ⟨hn, hxX⟩
        obtain ⟨y, ⟨hyX, hy⟩, _⟩ := functionValue_exists_unique hhMem hnx
        exact ⟨y, hyX, projectionStep hn hx hy⟩)
  have projectionUnique : ∀ n : ZFSet.{u}, n ∈ omegaTA →
      ∃! x : ZFSet.{u}, x ∈ X ∧ projection n x := by
    intro n hn
    obtain ⟨x, hxX, hx⟩ := projectionExists n hn
    refine ⟨x, ⟨hxX, hx⟩, ?_⟩
    intro y hy
    exact (ZFSet.pair_injective (funcFoundational_pair_value_unique huFunc hn hy.2 hx)).2

  -- TA-PRO-00427 construye la función proyectada y da su unicidad.
  have proj := TA_PRO_00427_unique_rule_function omegaTA X projection projectionUnique
  obtain ⟨f, ⟨hf, hfRule⟩, hfUnique⟩ := proj.1
  have hfGraph := proj.2 f hf hfRule
  have fValue {n x : ZFSet.{u}} (hn : n ∈ omegaTA) (hxX : x ∈ X) (hx : projection n x) :
      FunctionValue omegaTA X f n x :=
    (functionValue_iff_graph hfGraph).mpr (mem_relationGraph_iff.mpr ⟨hn, hxX, hx⟩)
  refine ⟨f, ⟨hf, fValue hz hx₀ huZero, ?_⟩, ?_⟩
  · intro n hn x y hx hy
    exact fValue (TA_PRO_00022_succ_closed hn) (functionValue_mem hhMem hy)
      (projectionStep hn (hfRule n hn x hx) hy)

  -- Cualquier otra solución satisface la misma regla de proyección.
  · intro g hg
    have hgMem : g ∈ functionSpace omegaTA X := TA_PRO_00014_mem_functionSpace_iff.mpr hg.1
    apply hfUnique g ⟨hg.1, ?_⟩
    apply TA_THM_00008_induction
      (fun n : ZFSet.{u} => ∀ x : ZFSet.{u}, FunctionValue omegaTA X g n x → projection n x)
    · intro x hx
      rw [functionValue_unique hgMem hz hx hg.2.1]
      exact huZero
    · intro n hn ih z hzg
      obtain ⟨x, ⟨hxX, hxg⟩, _⟩ := functionValue_exists_unique hgMem hn
      have hnx : ZFSet.pair n x ∈ S := mem_cartesianProductFoundational.mpr ⟨hn, hxX⟩
      obtain ⟨y, ⟨_, hy⟩, _⟩ := functionValue_exists_unique hhMem hnx
      have hyg := hg.2.2 n hn x y hxg hy
      rw [functionValue_unique hgMem (TA_PRO_00022_succ_closed hn) hzg hyg]
      exact projectionStep hn (ih x hxg) hy

end TratadoAnalisis.Naturals.Recursion
