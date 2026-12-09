import TratadoAnalisis.Foundations.RelationalFunctions

/-!
# Funciones definidas por una regla unívoca

TA-PRO-00427 (Proposición 0.6.3 bis). La regla es una relación sobre
dos portadores conjuntistas. La hipótesis de existencia y unicidad
permite construir el grafo por separación y el triple (A, B, G),
sin convertir la relación en una función de Lean por elección.
-/

namespace TratadoAnalisis.Foundations.RelationalFunctions

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace

/--
Existe una única función conjuntista de A en B cuyos valores satisfacen R.
El grafo de toda función que satisface esa condición es el obtenido por
separación a partir de R. La condición de unicidad no presupone la fórmula
del grafo.
-/
theorem TA_PRO_00427_unique_rule_function
    (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hR : ∀ a : ZFSet.{u}, a ∈ A → ∃! b : ZFSet.{u}, b ∈ B ∧ R a b) :
    (∃! f : ZFSet.{u}, IsFunctionTriple A B f ∧
      ∀ a : ZFSet.{u}, a ∈ A →
        ∀ b : ZFSet.{u}, FunctionValue A B f a b → R a b) ∧
    (∀ f : ZFSet.{u}, IsFunctionTriple A B f →
      (∀ a : ZFSet.{u}, a ∈ A →
        ∀ b : ZFSet.{u}, FunctionValue A B f a b → R a b) →
      f = functionTriple A B (relationGraph A B R)) := by
  let f := functionOfRelation A B R
  have hf : f ∈ functionSpace A B := functionOfRelation_mem hR
  have hRf : ∀ a : ZFSet.{u}, a ∈ A →
      ∀ b : ZFSet.{u}, FunctionValue A B f a b → R a b :=
    fun _ _ _ hb => (functionOfRelation_value_iff.mp hb).2.2
  have eqCanonical (g : ZFSet.{u}) (hg : IsFunctionTriple A B g)
      (hRg : ∀ a : ZFSet.{u}, a ∈ A →
        ∀ b : ZFSet.{u}, FunctionValue A B g a b → R a b) : g = f := by
    have hgMem := TA_PRO_00014_mem_functionSpace_iff.mpr hg
    apply (function_eq_iff_values hgMem hf).mpr
    intro a ha b c hb hc
    obtain ⟨w, _, hw⟩ := hR a ha
    have hbw := hw b ⟨functionValue_mem hgMem hb, hRg a ha b hb⟩
    have hcw := hw c ⟨functionValue_mem hf hc, hRf a ha c hc⟩
    exact hbw.trans hcw.symm
  exact ⟨⟨f, ⟨TA_PRO_00014_mem_functionSpace_iff.mp hf, hRf⟩,
    fun g hg => eqCanonical g hg.1 hg.2⟩, eqCanonical⟩

end TratadoAnalisis.Foundations.RelationalFunctions
