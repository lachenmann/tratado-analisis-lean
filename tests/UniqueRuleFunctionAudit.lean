import TratadoAnalisis.Foundations.UniqueRuleFunction

/-! Cotejo del enunciado y auditoría axiomática de TA-PRO-00427. -/

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Naturals.Recursion (IsFuncFoundational)

section
variable (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
variable (hR : ∀ a : ZFSet.{u}, a ∈ A → ∃! b : ZFSet.{u}, b ∈ B ∧ R a b)

/- La unicidad se prueba entre todas las funciones que cumplen la regla. -/
example : ∃! f : ZFSet.{u}, IsFunctionTriple A B f ∧
    ∀ a : ZFSet.{u}, a ∈ A →
      ∀ b : ZFSet.{u}, FunctionValue A B f a b → R a b :=
  (TA_PRO_00427_unique_rule_function A B R hR).1

/- El grafo de cualquier testigo satisface exactamente la fórmula de separación. -/
example {f G : ZFSet.{u}} (hG : f = functionTriple A B G)
    (hfunc : IsFuncFoundational A B G)
    (hRule : ∀ a : ZFSet.{u}, a ∈ A →
      ∀ b : ZFSet.{u}, FunctionValue A B f a b → R a b)
    (a b : ZFSet.{u}) :
    ZFSet.pair a b ∈ G ↔ a ∈ A ∧ b ∈ B ∧ R a b := by
  have he := (TA_PRO_00427_unique_rule_function A B R hR).2 f ⟨G, hG, hfunc⟩ hRule
  rw [functionTriple_graph_unique hG he]
  exact mem_relationGraph_iff
end

/- El dominio vacío es admisible, incluso para la regla siempre falsa. -/
example (B : ZFSet.{u}) :
    ∃! f : ZFSet.{u}, IsFunctionTriple (∅ : ZFSet.{u}) B f ∧
      ∀ a : ZFSet.{u}, a ∈ (∅ : ZFSet.{u}) →
        ∀ b : ZFSet.{u}, FunctionValue (∅ : ZFSet.{u}) B f a b → False := by
  have hR : ∀ a : ZFSet.{u}, a ∈ (∅ : ZFSet.{u}) →
      ∃! b : ZFSet.{u}, b ∈ B ∧ False := by
    intro a ha
    simp at ha
  exact (TA_PRO_00427_unique_rule_function (∅ : ZFSet.{u}) B (fun _ _ => False) hR).1

#print axioms TA_PRO_00427_unique_rule_function
