import TratadoAnalisis.Foundations.UnaryQuotient

/-!
# Biyectividad e inversas de triples conjuntistas

TA-DEF-00020, TA-THM-00004 y TA-NOT-00005 (§§0.6.6–8).
La inversa de una biyección se construye intercambiando los pares del
grafo por Separación. No se eligen preimágenes globalmente.
-/

namespace TratadoAnalisis.Foundations.FunctionInverse

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.UnaryQuotient (SurjectiveTriple)

/-- TA-DEF-00020: dos valores iguales solo pueden provenir de la misma entrada. -/
def InjectiveTriple (A B f : ZFSet.{u}) : Prop :=
  IsFunctionTriple A B f ∧
    ∀ ⦃a a' b : ZFSet.{u}⦄, FunctionValue A B f a b → FunctionValue A B f a' b → a = a'

/-- TA-DEF-00020: inyectividad y sobreyectividad del mismo triple. -/
def BijectiveTriple (A B f : ZFSet.{u}) : Prop :=
  InjectiveTriple A B f ∧ SurjectiveTriple A B f

/-- Las dos ecuaciones son igualdades literales de triples. -/
def IsTwoSidedInverse (A B f g : ZFSet.{u}) : Prop :=
  IsFunctionTriple B A g ∧
    composeTriple A B A g f = identityTriple A ∧
    composeTriple B A B f g = identityTriple B

private theorem functionValue_domain_mem {A B f a b : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hv : FunctionValue A B f a b) : a ∈ A := by
  obtain ⟨G, hG, hfunc⟩ := hf
  obtain ⟨a', ha, b', _, he⟩ := hfunc.1 _ ((functionValue_iff_graph hG).mp hv)
  exact (ZFSet.pair_injective he).1.symm ▸ ha

/-- TA-NOT-00005: el grafo inverso determina un triple cuando f es biyectiva. -/
def inverseTriple (A B f : ZFSet.{u}) (_hf : BijectiveTriple A B f) : ZFSet.{u} :=
  functionOfRelation B A (fun b a => FunctionValue A B f a b)

theorem inverseTriple_isFunction {A B f : ZFSet.{u}} (hf : BijectiveTriple A B f) :
    IsFunctionTriple B A (inverseTriple A B f hf) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro b hb
  obtain ⟨a, ha, hv⟩ := hf.2.2 b hb
  exact ⟨a, ⟨ha, hv⟩, fun _ hy => hf.1.2 hy.2 hv⟩

/-- La inversa invierte la evaluación relacional, sin efectuar una elección. -/
theorem inverseTriple_value_iff {A B f a b : ZFSet.{u}} (hf : BijectiveTriple A B f) :
    FunctionValue B A (inverseTriple A B f hf) b a ↔ FunctionValue A B f a b := by
  unfold inverseTriple
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hf.1.1) h,
      functionValue_domain_mem hf.1.1 h, h⟩⟩

/-- En el grafo original está el par (a,b) si y solo si en la inversa
se evalúa el par (b,a). -/
theorem inverseTriple_graph_iff {A B f G a b : ZFSet.{u}}
    (hf : BijectiveTriple A B f) (hG : f = functionTriple A B G) :
    FunctionValue B A (inverseTriple A B f hf) b a ↔ ZFSet.pair a b ∈ G :=
  (inverseTriple_value_iff hf).trans (functionValue_iff_graph hG)

theorem inverseTriple_isTwoSided {A B f : ZFSet.{u}} (hf : BijectiveTriple A B f) :
    IsTwoSidedInverse A B f (inverseTriple A B f hf) := by
  let g := inverseTriple A B f hf
  have hg : IsFunctionTriple B A g := inverseTriple_isFunction hf
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf.1.1
  refine ⟨hg, ?_, ?_⟩
  · apply (function_eq_iff_values
      (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hf.1.1 hg))
      (TA_PRO_00014_mem_functionSpace_iff.mpr (identityTriple_isFunction A))).mpr
    intro a ha x y hx hy
    obtain ⟨b, _, hfb, hgx⟩ := (composeTriple_value_iff ha hg).mp hx
    have he := hf.1.2 ((inverseTriple_value_iff hf).mp hgx) hfb
    exact he.trans (identityTriple_value_iff.mp hy).2.symm
  · apply (function_eq_iff_values
      (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction hg hf.1.1))
      (TA_PRO_00014_mem_functionSpace_iff.mpr (identityTriple_isFunction B))).mpr
    intro b hb x y hx hy
    obtain ⟨a, ha, hga, hfx⟩ := (composeTriple_value_iff hb hf.1.1).mp hx
    have he := functionValue_unique hfM ha hfx ((inverseTriple_value_iff hf).mp hga)
    exact he.trans (identityTriple_value_iff.mp hy).2.symm

theorem bijectiveTriple_of_inverse {A B f g : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hg : IsTwoSidedInverse A B f g) :
    BijectiveTriple A B f := by
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  have hgM := TA_PRO_00014_mem_functionSpace_iff.mpr hg.1
  refine ⟨⟨hf, ?_⟩, ⟨hf, ?_⟩⟩
  · intro a a' b hfb hfb'
    have ha := functionValue_domain_mem hf hfb
    have ha' := functionValue_domain_mem hf hfb'
    have hb := functionValue_mem hfM hfb
    obtain ⟨x, ⟨_, hgx⟩, _⟩ := functionValue_exists_unique hgM hb
    have hax := (composeTriple_value_iff ha hg.1).mpr ⟨b, hb, hfb, hgx⟩
    have hax' := (composeTriple_value_iff ha' hg.1).mpr ⟨b, hb, hfb', hgx⟩
    rw [hg.2.1] at hax hax'
    exact (identityTriple_value_iff.mp hax).2.symm.trans (identityTriple_value_iff.mp hax').2
  · intro b hb
    obtain ⟨a, ⟨ha, hga⟩, _⟩ := functionValue_exists_unique hgM hb
    obtain ⟨y, ⟨_, hfy⟩, _⟩ := functionValue_exists_unique hfM ha
    have hby := (composeTriple_value_iff hb hf).mpr ⟨a, ha, hga, hfy⟩
    rw [hg.2.2] at hby
    exact ⟨a, ha, (identityTriple_value_iff.mp hby).2 ▸ hfy⟩

/-- Unicidad de la inversa mediante las leyes de composición de triples. -/
theorem twoSidedInverse_unique {A B f g g' : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (hg : IsTwoSidedInverse A B f g)
    (hg' : IsTwoSidedInverse A B f g') : g = g' := by
  calc
    g = composeTriple B B A g (identityTriple B) :=
      (TA_PRO_00012_compose_identity hg.1).2.symm
    _ = composeTriple B B A g (composeTriple B A B f g') :=
      congrArg (composeTriple B B A g) hg'.2.2.symm
    _ = composeTriple B A A (composeTriple A B A g f) g' :=
      TA_PRO_00012_compose_assoc hg'.1 hf hg.1
    _ = composeTriple B A A (identityTriple A) g' :=
      congrArg (fun k => composeTriple B A A k g') hg.2.1
    _ = g' := (TA_PRO_00012_compose_identity hg'.1).1

/-- TA-THM-00004: caracterización por una única inversa por ambos lados. -/
theorem TA_THM_00004_bijective_iff_existsUnique_inverse {A B f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) :
    BijectiveTriple A B f ↔ ∃! g : ZFSet.{u}, IsTwoSidedInverse A B f g := by
  constructor
  · intro hBij
    have hInv := inverseTriple_isTwoSided hBij
    exact ⟨inverseTriple A B f hBij, hInv, fun _ h => twoSidedInverse_unique hf h hInv⟩
  · rintro ⟨g, hg, _⟩
    exact bijectiveTriple_of_inverse hf hg

end TratadoAnalisis.Foundations.FunctionInverse
