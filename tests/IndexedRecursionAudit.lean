import TratadoAnalisis.Naturals.IndexedRecursion

/-! Cotejo del enunciado, prueba de un paso genuinamente indexado y auditoría axiomática. -/

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions

/- El enunciado completo, desplegado sin el nuevo predicado. -/
example {X x₀ h : ZFSet.{u}} (hx₀ : x₀ ∈ X)
    (hh : IsFunctionTriple (cartesianProductFoundational omegaTA X) X h) :
    ∃! f : ZFSet.{u},
      IsFunctionTriple omegaTA X f ∧
      FunctionValue omegaTA X f (∅ : ZFSet.{u}) x₀ ∧
      ∀ n : ZFSet.{u}, n ∈ omegaTA → ∀ x y : ZFSet.{u},
        FunctionValue omegaTA X f n x →
        FunctionValue (cartesianProductFoundational omegaTA X) X h (ZFSet.pair n x) y →
        FunctionValue omegaTA X f (succ n) y :=
  TA_COR_00139_indexed_recursion hx₀ hh

private def predecessorStepGraph : ZFSet.{u} :=
  binaryMapGraph omegaTA omegaTA (fun n _ => n)

private def predecessorStep : ZFSet.{u} :=
  functionTriple (cartesianProductFoundational omegaTA omegaTA) omegaTA predecessorStepGraph

private theorem predecessorStep_isFunction :
    IsFunctionTriple (cartesianProductFoundational omegaTA omegaTA) omegaTA predecessorStep :=
  TA_DEF_00018_functionTriple_iff.mpr (binaryMapGraph_isFunc (fun _ _ hn _ => hn))

private theorem predecessorStep_value {n x : ZFSet.{u}}
    (hn : n ∈ omegaTA) (hx : x ∈ omegaTA) :
    FunctionValue (cartesianProductFoundational omegaTA omegaTA) omegaTA
      predecessorStep (ZFSet.pair n x) n :=
  (functionValue_iff_graph (G := predecessorStepGraph) rfl).mpr
    (mem_binaryMapGraph_iff.mpr ⟨hn, hx, hn, rfl⟩)

/- Para h(n,x) = n, la misma entrada x = 0 en los pasos 0 y 1 produce
   salidas distintas: f(1) = 0 y f(2) = 1. -/
example : ∃ f : ZFSet.{u}, IsIndexedRecursive omegaTA (∅ : ZFSet.{u}) predecessorStep f ∧
    FunctionValue omegaTA omegaTA f (succ (∅ : ZFSet.{u})) (∅ : ZFSet.{u}) ∧
    FunctionValue omegaTA omegaTA f (succ (succ (∅ : ZFSet.{u}))) (succ (∅ : ZFSet.{u})) ∧
    (∅ : ZFSet.{u}) ≠ succ (∅ : ZFSet.{u}) := by
  have hz : (∅ : ZFSet.{u}) ∈ omegaTA := omegaTA_isInductive.1
  obtain ⟨f, hf, _⟩ := TA_COR_00139_indexed_recursion hz predecessorStep_isFunction
  have h₁ := hf.2.2 ∅ hz ∅ ∅ hf.2.1 (predecessorStep_value hz hz)
  have hs := TA_PRO_00022_succ_closed hz
  have h₂ := hf.2.2 (succ ∅) hs ∅ (succ ∅) h₁ (predecessorStep_value hs hz)
  exact ⟨f, hf, h₁, h₂, Ne.symm (TA_PRO_00023_succ_ne_zero ∅)⟩

#print axioms IsIndexedRecursive
#print axioms TA_COR_00139_indexed_recursion
