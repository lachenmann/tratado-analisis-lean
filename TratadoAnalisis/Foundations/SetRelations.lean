import TratadoAnalisis.Foundations.BinaryQuotient
import TratadoAnalisis.Foundations.FunctionComposition
import TratadoAnalisis.Foundations.FunctionInverse

/-!
# Relaciones binarias conjuntistas

TA-DEF-00009–00014 y TA-PRO-00007 (§0.4). Las relaciones son
subconjuntos del producto cartesiano. El recorrido y el dominio,
la inversa y la composición se construyen por Separación.
-/

namespace TratadoAnalisis.Foundations.SetRelations

universe u

open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational mem_cartesianProductFoundational)
open TratadoAnalisis.Foundations.BinaryQuotient (EquivalenceOn)
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionInverse

/-- TA-DEF-00009: una relación de A en B es un subconjunto de A × B. -/
def IsRelation (A B R : ZFSet.{u}) : Prop :=
  R ⊆ cartesianProductFoundational A B

abbrev Relates (R a b : ZFSet.{u}) : Prop :=
  ZFSet.pair a b ∈ R

theorem relates_mem {A B R a b : ZFSet.{u}}
    (hR : IsRelation A B R) (h : Relates R a b) : a ∈ A ∧ b ∈ B :=
  mem_cartesianProductFoundational.mp (hR h)

/-- TA-DEF-00010: dominio y recorrido extraídos de los pares de la relación. -/
def relationDomain (A B R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun a => ∃ b ∈ B, Relates R a b) A

def relationRange (A B R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun b => ∃ a ∈ A, Relates R a b) B

theorem mem_relationDomain_iff {A B R a : ZFSet.{u}} :
    a ∈ relationDomain A B R ↔ a ∈ A ∧ ∃ b ∈ B, Relates R a b :=
  ZFSet.mem_sep

theorem mem_relationRange_iff {A B R b : ZFSet.{u}} :
    b ∈ relationRange A B R ↔ b ∈ B ∧ ∃ a ∈ A, Relates R a b :=
  ZFSet.mem_sep

/-- TA-DEF-00011: se invierten los pares dentro del producto B × A. -/
def relationInverse (A B R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b : ZFSet.{u}, z = ZFSet.pair b a ∧ Relates R a b)
    (cartesianProductFoundational B A)

theorem relates_relationInverse_iff {A B R a b : ZFSet.{u}} :
    Relates (relationInverse A B R) b a ↔ b ∈ B ∧ a ∈ A ∧ Relates R a b := by
  constructor
  · intro h
    obtain ⟨hp, x, y, he, hr⟩ := ZFSet.mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    exact ⟨(mem_cartesianProductFoundational.mp hp).1,
      (mem_cartesianProductFoundational.mp hp).2, hr⟩
  · rintro ⟨hb, ha, hr⟩
    exact ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr ⟨hb, ha⟩, a, b, rfl, hr⟩

/-- TA-DEF-00012: S después de R, con un testigo intermedio en B. -/
def relationCompose (A B C S R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a c : ZFSet.{u}, z = ZFSet.pair a c ∧
      ∃ b ∈ B, Relates R a b ∧ Relates S b c)
    (cartesianProductFoundational A C)

theorem relates_relationCompose_iff {A B C S R a c : ZFSet.{u}} :
    Relates (relationCompose A B C S R) a c ↔
      a ∈ A ∧ c ∈ C ∧ ∃ b ∈ B, Relates R a b ∧ Relates S b c := by
  constructor
  · intro h
    obtain ⟨hp, x, y, he, hr⟩ := ZFSet.mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    obtain ⟨ha, hc⟩ := mem_cartesianProductFoundational.mp hp
    exact ⟨ha, hc, hr⟩
  · rintro ⟨ha, hc, hr⟩
    exact ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr ⟨ha, hc⟩, a, c, rfl, hr⟩

/-- TA-PRO-00007: ambas inclusiones se obtienen de la Separación
en el producto correspondiente, incluso sin hipótesis sobre R y S. -/
theorem TA_PRO_00007_inverse_and_compose_typed (A B C S R : ZFSet.{u}) :
    IsRelation B A (relationInverse A B R) ∧ IsRelation A C (relationCompose A B C S R) :=
  ⟨fun _ hz => (ZFSet.mem_sep.mp hz).1, fun _ hz => (ZFSet.mem_sep.mp hz).1⟩

/-- TA-DEF-00013: propiedades de los pares de una relación sobre A. -/
def RelReflexive (A R : ZFSet.{u}) : Prop :=
  ∀ a ∈ A, Relates R a a

def RelSymmetric (A R : ZFSet.{u}) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relates R a b → Relates R b a

def RelAntisymmetric (A R : ZFSet.{u}) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relates R a b → Relates R b a → a = b

def RelTransitive (A R : ZFSet.{u}) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, Relates R a b → Relates R b c → Relates R a c

def RelTotal (A R : ZFSet.{u}) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Relates R a b ∨ Relates R b a

/-- TA-DEF-00014: la relación es reflexiva, simétrica y transitiva. -/
def IsEquivalenceRelation (A R : ZFSet.{u}) : Prop :=
  IsRelation A A R ∧ RelReflexive A R ∧ RelSymmetric A R ∧ RelTransitive A R

/-- La relación por pares puede usarse en las construcciones de cocientes. -/
theorem isEquivalenceRelation_iff_equivalenceOn {A R : ZFSet.{u}} (hR : IsRelation A A R) :
    IsEquivalenceRelation A R ↔ EquivalenceOn A (Relates R) := by
  constructor
  · rintro ⟨_, hr, hs, ht⟩
    exact ⟨fun ha => hr _ ha, fun ha hb => hs _ ha _ hb, fun ha hb hc => ht _ ha _ hb _ hc⟩
  · intro h
    exact ⟨hR, fun _ ha => h.refl ha, fun _ ha _ hb => h.symm ha hb,
      fun _ ha _ hb _ hc => h.trans ha hb hc⟩

/-- La composición de funciones evalúa precisamente la relación compuesta. -/
theorem composeTriple_value_iff_relates {A B C f g R S a c : ZFSet.{u}}
    (hfR : f = functionTriple A B R) (hgS : g = functionTriple B C S)
    (ha : a ∈ A) (hc : c ∈ C) (hg : IsFunctionTriple B C g) :
    FunctionValue A C (composeTriple A B C g f) a c ↔
      Relates (relationCompose A B C S R) a c := by
  rw [composeTriple_graph_iff hfR hgS ha hg, relates_relationCompose_iff]
  exact ⟨fun h => ⟨ha, hc, h⟩, fun h => h.2.2⟩

/-- La inversa de una biyección usa precisamente la relación inversa. -/
theorem inverseTriple_value_iff_relates {A B f R a b : ZFSet.{u}}
    (hf : BijectiveTriple A B f) (hfR : f = functionTriple A B R)
    (ha : a ∈ A) (hb : b ∈ B) :
    FunctionValue B A (inverseTriple A B f hf) b a ↔
      Relates (relationInverse A B R) b a := by
  rw [inverseTriple_graph_iff hf hfR, relates_relationInverse_iff]
  exact ⟨fun h => ⟨hb, ha, h⟩, fun h => h.2.2⟩

end TratadoAnalisis.Foundations.SetRelations
