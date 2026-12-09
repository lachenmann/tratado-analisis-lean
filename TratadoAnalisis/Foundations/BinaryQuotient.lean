import TratadoAnalisis.Foundations.UniqueRuleFunction

/-!
# Definición binaria sobre clases

TA-THM-00023 (Teorema 2.3.1), TA-PRF-00073.
El cociente es el conjunto de clases dentro de la potencia del dominio.
El grafo descendido se forma por Separación; sus valores no requieren
seleccionar representantes para todas las clases.
-/

namespace TratadoAnalisis.Foundations.BinaryQuotient

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Naturals.Recursion

/-- Equivalencia sobre el portador, sin condiciones fuera de él. -/
structure EquivalenceOn (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  refl : ∀ {a}, a ∈ A → R a a
  symm : ∀ {a b}, a ∈ A → b ∈ A → R a b → R b a
  trans : ∀ {a b c}, a ∈ A → b ∈ A → c ∈ A → R a b → R b c → R a c

/-- La clase del representante se separa dentro del portador. -/
def classOf (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (R a) A

theorem classOf_eq_iff {A a b : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (ha : a ∈ A) (hb : b ∈ A) :
    classOf A R a = classOf A R b ↔ R a b := by
  constructor
  · intro h
    have hself : b ∈ classOf A R b := ZFSet.mem_sep.mpr ⟨hb, hR.refl hb⟩
    rw [← h] at hself
    exact (ZFSet.mem_sep.mp hself).2
  · intro hab
    apply ZFSet.ext
    intro c
    constructor
    · intro hc
      obtain ⟨hcA, hac⟩ := ZFSet.mem_sep.mp hc
      exact ZFSet.mem_sep.mpr ⟨hcA, hR.trans hb ha hcA (hR.symm ha hb hab) hac⟩
    · intro hc
      obtain ⟨hcA, hbc⟩ := ZFSet.mem_sep.mp hc
      exact ZFSet.mem_sep.mpr ⟨hcA, hR.trans ha hb hcA hab hbc⟩

/-- El conjunto de clases, construido dentro de la potencia de A. -/
def quotientSet (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun C => ∃ a ∈ A, C = classOf A R a) (ZFSet.powerset A)

theorem mem_quotientSet_iff {A C : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop} :
    C ∈ quotientSet A R ↔ ∃ a ∈ A, C = classOf A R a := by
  constructor
  · exact fun h => (ZFSet.mem_sep.mp h).2
  · rintro ⟨a, ha, rfl⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (fun _ hz =>
      (ZFSet.mem_sep.mp hz).1), a, ha, rfl⟩

/-- Cambiar ambos representantes por otros equivalentes no altera el valor. -/
def RespectsBinaryQuotient (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (ψ : ZFSet.{u}) : Prop :=
  ∀ ⦃a a' b b' y y' : ZFSet.{u}⦄, R a a' → R b b' →
    FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y →
    FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a' b') y' →
    y = y'

/-- La fórmula de Separación de TA-PRF-00073, antes de probar funcionalidad. -/
def binaryQuotientRule (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (ψ p y : ZFSet.{u}) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A,
    p = ZFSet.pair (classOf A R a) (classOf A R b) ∧
    FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y

private theorem eval_pair_mem {A B ψ a b y : ZFSet.{u}}
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ)
    (hv : FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y) :
    a ∈ A ∧ b ∈ A := by
  obtain ⟨G, hG, hfunc⟩ := hψ
  obtain ⟨p, hp, z, _, he⟩ := hfunc.1 _ ((functionValue_iff_graph hG).mp hv)
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
  exact mem_cartesianProductFoundational.mp hp

/-- La función candidata se construye sin elegir representantes. -/
def binaryQuotientLift (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (ψ : ZFSet.{u}) : ZFSet.{u} :=
  let Q := quotientSet A R
  functionOfRelation (cartesianProductFoundational Q Q) B (binaryQuotientRule A B R ψ)

/-- El grafo de la candidata satisface exactamente la fórmula editorial. -/
theorem binaryQuotientLift_value_iff {A B ψ p y : ZFSet.{u}}
    {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ) :
    FunctionValue (cartesianProductFoundational (quotientSet A R) (quotientSet A R))
      B (binaryQuotientLift A B R ψ) p y ↔ binaryQuotientRule A B R ψ p y := by
  unfold binaryQuotientLift
  rw [functionOfRelation_value_iff]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro ⟨a, ha, b, hb, rfl, hv⟩
  exact ⟨mem_cartesianProductFoundational.mpr
      ⟨mem_quotientSet_iff.mpr ⟨a, ha, rfl⟩, mem_quotientSet_iff.mpr ⟨b, hb, rfl⟩⟩,
    functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hψ) hv,
    a, ha, b, hb, rfl, hv⟩

private theorem binaryQuotientRule_unique
    {A B ψ : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R)
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ)
    (hcompat : RespectsBinaryQuotient A B R ψ) :
    let Q := quotientSet A R
    ∀ p ∈ cartesianProductFoundational Q Q, ∃! y, y ∈ B ∧ binaryQuotientRule A B R ψ p y := by
  intro Q p hp
  obtain ⟨C, hC, D, hD, rfl⟩ := (ZFSet.mem_sep.mp hp).2
  obtain ⟨a, ha, rfl⟩ := mem_quotientSet_iff.mp hC
  obtain ⟨b, hb, rfl⟩ := mem_quotientSet_iff.mp hD
  obtain ⟨y, ⟨hy, hv⟩, _⟩ := functionValue_exists_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr hψ)
    (mem_cartesianProductFoundational.mpr ⟨ha, hb⟩)
  refine ⟨y, ⟨hy, a, ha, b, hb, rfl, hv⟩, ?_⟩
  rintro z ⟨_, a', ha', b', hb', he, hz⟩
  obtain ⟨hca, hcb⟩ := ZFSet.pair_injective he
  exact hcompat ((classOf_eq_iff hR ha' ha).mp hca.symm)
    ((classOf_eq_iff hR hb' hb).mp hcb.symm) hz hv

/-- La candidata canónica es una función y satisface la ecuación de descenso. -/
theorem binaryQuotientLift_factor {A B ψ : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R)
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ)
    (hcompat : RespectsBinaryQuotient A B R ψ) :
    let Q := quotientSet A R
    let P := cartesianProductFoundational Q Q
    let g := binaryQuotientLift A B R ψ
    IsFunctionTriple P B g ∧
      ∀ a b y : ZFSet.{u},
        FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y →
        FunctionValue P B g (ZFSet.pair (classOf A R a) (classOf A R b)) y := by
  constructor
  · exact TA_PRO_00014_mem_functionSpace_iff.mp
      (functionOfRelation_mem (binaryQuotientRule_unique hR hψ hcompat))
  · intro a b y hv
    obtain ⟨ha, hb⟩ := eval_pair_mem hψ hv
    exact (binaryQuotientLift_value_iff hψ).mpr ⟨a, ha, b, hb, rfl, hv⟩

/-- TA-THM-00023: existe una única función de Q × Q en B que satisface
la ecuación de descenso para todos los representantes. -/
theorem TA_THM_00023_binary_quotient
    (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (ψ : ZFSet.{u})
    (hR : EquivalenceOn A R)
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ)
    (hcompat : RespectsBinaryQuotient A B R ψ) :
    let Q := quotientSet A R
    ∃! g : ZFSet.{u}, IsFunctionTriple (cartesianProductFoundational Q Q) B g ∧
      ∀ a b y : ZFSet.{u},
        FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y →
        FunctionValue (cartesianProductFoundational Q Q) B g
          (ZFSet.pair (classOf A R a) (classOf A R b)) y := by
  let Q := quotientSet A R
  let P := cartesianProductFoundational Q Q
  refine ⟨binaryQuotientLift A B R ψ, binaryQuotientLift_factor hR hψ hcompat, ?_⟩
  rintro g ⟨hg, hEquation⟩
  have hgMem : g ∈ functionSpace P B := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  apply (TA_PRO_00427_unique_rule_function P B (binaryQuotientRule A B R ψ)
    (binaryQuotientRule_unique hR hψ hcompat)).2 g hg
  intro p hp z hz
  obtain ⟨C, hC, D, hD, rfl⟩ := (ZFSet.mem_sep.mp hp).2
  obtain ⟨a, ha, rfl⟩ := mem_quotientSet_iff.mp hC
  obtain ⟨b, hb, rfl⟩ := mem_quotientSet_iff.mp hD
  obtain ⟨y, ⟨_, hv⟩, _⟩ := functionValue_exists_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr hψ)
    (mem_cartesianProductFoundational.mpr ⟨ha, hb⟩)
  have hzy : z = y := functionValue_unique hgMem hp hz (hEquation a b y hv)
  exact ⟨a, ha, b, hb, rfl, hzy.symm ▸ hv⟩

end TratadoAnalisis.Foundations.BinaryQuotient
