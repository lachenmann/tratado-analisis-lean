import TratadoAnalisis.Foundations.UniqueRuleFunction

/-!
# Identidad y composición de funciones conjuntistas

TA-DEF-00019 y TA-PRO-00012 (§§0.6.4–5). Los constructores devuelven
triples de dominio, codominio y grafo. La composición se obtiene por
Separación y el valor intermedio se usa como testigo, no como selección.
-/

namespace TratadoAnalisis.Foundations.FunctionComposition

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions

/-- La identidad es el triple cuyo grafo es la diagonal. -/
def identityTriple (A : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation A A (fun a b => b = a)

theorem identityTriple_isFunction (A : ZFSet.{u}) :
    IsFunctionTriple A A (identityTriple A) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro a ha
  exact ⟨a, ⟨ha, rfl⟩, fun _ h => h.2⟩

theorem identityTriple_value_iff {A a b : ZFSet.{u}} :
    FunctionValue A A (identityTriple A) a b ↔ a ∈ A ∧ b = a := by
  unfold identityTriple
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨ha, h⟩ => ⟨ha, h.symm ▸ ha, h⟩⟩

/-- El triple de la composición g ∘ f. Los dos grafos se evalúan
relacionalmente sobre un testigo en B. -/
def composeTriple (A B C g f : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation A C (fun a c => ∃ b ∈ B,
    FunctionValue A B f a b ∧ FunctionValue B C g b c)

theorem composeTriple_isFunction {A B C g f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hg : IsFunctionTriple B C g) :
    IsFunctionTriple A C (composeTriple A B C g f) := by
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  have hgM := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro a ha
  obtain ⟨b, ⟨hb, hfb⟩, _⟩ := functionValue_exists_unique hfM ha
  obtain ⟨c, ⟨hc, hgc⟩, _⟩ := functionValue_exists_unique hgM hb
  refine ⟨c, ⟨hc, b, hb, hfb, hgc⟩, ?_⟩
  rintro y ⟨_, d, _, hfd, hgy⟩
  have he := functionValue_unique hfM ha hfd hfb
  exact functionValue_unique hgM hb (he ▸ hgy) hgc

/-- Ecuación de evaluación de la composición, con la entrada en su dominio.
Al desplegar FunctionValue, expresa la composición relacional de los grafos. -/
theorem composeTriple_value_iff {A B C g f a c : ZFSet.{u}}
    (ha : a ∈ A) (hg : IsFunctionTriple B C g) :
    FunctionValue A C (composeTriple A B C g f) a c ↔
      ∃ b ∈ B, FunctionValue A B f a b ∧ FunctionValue B C g b c := by
  unfold composeTriple
  rw [functionOfRelation_value_iff]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro ⟨b, hb, hfb, hgc⟩
  exact ⟨ha, functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hg) hgc, b, hb, hfb, hgc⟩

/-- TA-DEF-00019 en términos de los grafos y sus pares. -/
theorem composeTriple_graph_iff {A B C f g G H a c : ZFSet.{u}}
    (hfG : f = functionTriple A B G) (hgH : g = functionTriple B C H)
    (ha : a ∈ A) (hg : IsFunctionTriple B C g) :
    FunctionValue A C (composeTriple A B C g f) a c ↔
      ∃ b ∈ B, ZFSet.pair a b ∈ G ∧ ZFSet.pair b c ∈ H := by
  constructor
  · intro h
    obtain ⟨b, hb, hfb, hgc⟩ := (composeTriple_value_iff ha hg).mp h
    exact ⟨b, hb, (functionValue_iff_graph hfG).mp hfb, (functionValue_iff_graph hgH).mp hgc⟩
  · rintro ⟨b, hb, hfb, hgc⟩
    exact (composeTriple_value_iff ha hg).mpr
      ⟨b, hb, (functionValue_iff_graph hfG).mpr hfb, (functionValue_iff_graph hgH).mpr hgc⟩

/-- TA-PRO-00012: asociatividad como igualdad de triples conjuntistas. -/
theorem TA_PRO_00012_compose_assoc {A B C D h g f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hg : IsFunctionTriple B C g) (hh : IsFunctionTriple C D h) :
    composeTriple A C D h (composeTriple A B C g f) =
      composeTriple A B D (composeTriple B C D h g) f := by
  have hgF := composeTriple_isFunction hf hg
  have hhG := composeTriple_isFunction hg hh
  have hL := TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hgF hh)
  have hR := TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hf hhG)
  apply (function_eq_iff_values hL hR).mpr
  intro a ha x y hx hy
  obtain ⟨c, hc, hgc, hcx⟩ := (composeTriple_value_iff ha hh).mp hx
  obtain ⟨b, hb, hfb, hbc⟩ := (composeTriple_value_iff ha hg).mp hgc
  have hbx := (composeTriple_value_iff hb hh).mpr ⟨c, hc, hbc, hcx⟩
  exact functionValue_unique hR ha ((composeTriple_value_iff ha hhG).mpr ⟨b, hb, hfb, hbx⟩) hy

/-- TA-PRO-00012: las dos leyes de identidad conservan el triple entero. -/
theorem TA_PRO_00012_compose_identity {A B f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) :
    composeTriple A B B (identityTriple B) f = f ∧
      composeTriple A A B f (identityTriple A) = f := by
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  have hIdA := identityTriple_isFunction A
  have hIdB := identityTriple_isFunction B
  constructor
  · apply (function_eq_iff_values
      (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hf hIdB)) hfM).mpr
    intro a ha x y hx hy
    obtain ⟨b, _, hfb, hbx⟩ := (composeTriple_value_iff ha hIdB).mp hx
    have he := (identityTriple_value_iff.mp hbx).2
    exact functionValue_unique hfM ha (he.symm ▸ hfb) hy
  · apply (function_eq_iff_values
      (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hIdA hf)) hfM).mpr
    intro a ha x y hx hy
    obtain ⟨b, _, hab, hbx⟩ := (composeTriple_value_iff ha hf).mp hx
    have he := (identityTriple_value_iff.mp hab).2
    exact functionValue_unique hfM ha (he ▸ hbx) hy

end TratadoAnalisis.Foundations.FunctionComposition
