import TratadoAnalisis.Dedekind.Division
import TratadoAnalisis.Foundations.FunctionSpace

/-! Evaluación de los triples conjuntistas del producto, el inverso y la división. -/

namespace TratadoAnalisis.Dedekind.Chapter06Multiplicative

universe u

open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.Division
open TratadoAnalisis.Dedekind.Inverse
open TratadoAnalisis.Dedekind.Multiplication
open TratadoAnalisis.Dedekind.Nonzero
open TratadoAnalisis.Dedekind.PositiveInverse
open TratadoAnalisis.Dedekind.PositiveMultiplication
open TratadoAnalisis.Dedekind.Positivity
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue functionValue_iff_graph)
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational)

/-- La parte positiva de una cortadura estrictamente positiva tiene un miembro. -/
theorem positivePart_ne_empty (em : ∀ p : Prop, p ∨ ¬p)
    {α : ZFSet.{u}} (hα : α ∈ positiveCutsTA) : positivePart α ≠ ∅ := by
  have hp := TA_DEF_00091_mem_positiveCuts_iff.mp hα
  obtain ⟨a, ha, h0a⟩ := (TA_LEM_00023_characterizations em hp.1.2.1).2.2.mp hp
  have hm := TA_DEF_00092_mem_positivePart_iff.mpr ⟨ha, h0a⟩
  intro he
  exact ZFSet.notMem_empty a (he ▸ hm)

theorem positiveMul_value_iff {α β γ : ZFSet.{u}} :
    FunctionValue (cartesianProductFoundational positiveCutsTA positiveCutsTA)
      positiveCutsTA positiveMulFunction (ZFSet.pair α β) γ ↔
      α ∈ positiveCutsTA ∧ β ∈ positiveCutsTA ∧
        γ ∈ positiveCutsTA ∧ γ = dedPositiveMul α β :=
  (functionValue_iff_graph rfl).trans mem_positiveMulGraph_iff

theorem dedMul_value_iff {α β γ : ZFSet.{u}} :
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedMulFunction (ZFSet.pair α β) γ ↔
      α ∈ dedekindCutsTA ∧ β ∈ dedekindCutsTA ∧
        γ ∈ dedekindCutsTA ∧ γ = dedMul α β :=
  (functionValue_iff_graph rfl).trans mem_dedMulGraph_iff

theorem positiveInv_value_iff {α β : ZFSet.{u}} :
    FunctionValue positiveCutsTA positiveCutsTA positiveInvFunction α β ↔
      α ∈ positiveCutsTA ∧ β ∈ positiveCutsTA ∧ β = dedPositiveInv α :=
  (functionValue_iff_graph rfl).trans mem_positiveInvGraph_iff

/-- Tanto el dominio como el codominio excluyen la cortadura nula. -/
theorem dedInv_value_iff {α β : ZFSet.{u}} :
    FunctionValue nonzeroCutsTA nonzeroCutsTA dedInvFunction α β ↔
      α ∈ nonzeroCutsTA ∧ β ∈ nonzeroCutsTA ∧ β = dedInvValue α :=
  (functionValue_iff_graph rfl).trans mem_dedInvGraph_iff

/-- En la división solo el segundo operando pertenece al conjunto de no nulos. -/
theorem dedDiv_value_iff {α β γ : ZFSet.{u}} :
    FunctionValue (cartesianProductFoundational dedekindCutsTA nonzeroCutsTA)
      dedekindCutsTA dedDivFunction (ZFSet.pair α β) γ ↔
      α ∈ dedekindCutsTA ∧ β ∈ nonzeroCutsTA ∧
        γ ∈ dedekindCutsTA ∧ γ = dedDiv α β :=
  (functionValue_iff_graph rfl).trans mem_dedDivGraph_iff

end TratadoAnalisis.Dedekind.Chapter06Multiplicative
