import TratadoAnalisis.Foundations.BinaryQuotient
import TratadoAnalisis.Foundations.FunctionComposition

/-!
# Proyección y descenso unario a cocientes

TA-DEF-00023, TA-PRO-00015 y TA-THM-00005 (§§0.6.13–15).
El cociente consta de clases conjuntistas y la ecuación de descenso
es una igualdad literal de triples. Se usa un representante local
cuando se demuestra existencia o unicidad, sin elegir uno por clase.
-/

namespace TratadoAnalisis.Foundations.UnaryQuotient

universe u

open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.RelationalFunctions

/-- TA-DEF-00023: el triple de la proyección, con grafo C = [a]. -/
def quotientProjection (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  functionOfRelation A (quotientSet A R) (fun a C => C = classOf A R a)

theorem quotientProjection_isFunction (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    IsFunctionTriple A (quotientSet A R) (quotientProjection A R) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro a ha
  exact ⟨classOf A R a, ⟨mem_quotientSet_iff.mpr ⟨a, ha, rfl⟩, rfl⟩, fun _ h => h.2⟩

theorem quotientProjection_value_iff {A a C : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop} :
    FunctionValue A (quotientSet A R) (quotientProjection A R) a C ↔
      a ∈ A ∧ C = classOf A R a := by
  unfold quotientProjection
  rw [functionOfRelation_value_iff]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, ?_⟩
  rintro ⟨ha, rfl⟩
  exact ⟨ha, mem_quotientSet_iff.mpr ⟨a, ha, rfl⟩, rfl⟩

/-- Sobreyectividad de un triple funcional respecto de su codominio. -/
def SurjectiveTriple (A B f : ZFSet.{u}) : Prop :=
  IsFunctionTriple A B f ∧ ∀ b ∈ B, ∃ a ∈ A, FunctionValue A B f a b

/-- TA-PRO-00015: toda clase se alcanza por la proyección. -/
theorem TA_PRO_00015_quotientProjection_surjective
    (A : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    SurjectiveTriple A (quotientSet A R) (quotientProjection A R) := by
  refine ⟨quotientProjection_isFunction A R, ?_⟩
  intro C hC
  obtain ⟨a, ha, he⟩ := mem_quotientSet_iff.mp hC
  exact ⟨a, ha, quotientProjection_value_iff.mpr ⟨ha, he⟩⟩

/-- La evaluación original es constante sobre representantes equivalentes. -/
def RespectsUnaryQuotient (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (φ : ZFSet.{u}) : Prop :=
  ∀ ⦃a a' b b' : ZFSet.{u}⦄, R a a' →
    FunctionValue A B φ a b → FunctionValue A B φ a' b' → b = b'

/-- La fórmula existencial de TA-PRF-00023 para separar el grafo. -/
def unaryQuotientRule (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (φ C b : ZFSet.{u}) : Prop :=
  ∃ a ∈ A, C = classOf A R a ∧ FunctionValue A B φ a b

def unaryQuotientLift (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (φ : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation (quotientSet A R) B (unaryQuotientRule A B R φ)

theorem unaryQuotientLift_value_iff {A B φ C b : ZFSet.{u}}
    {R : ZFSet.{u} → ZFSet.{u} → Prop} (hφ : IsFunctionTriple A B φ) :
    FunctionValue (quotientSet A R) B (unaryQuotientLift A B R φ) C b ↔
      unaryQuotientRule A B R φ C b := by
  unfold unaryQuotientLift
  rw [functionOfRelation_value_iff]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro ⟨a, ha, he, hv⟩
  exact ⟨mem_quotientSet_iff.mpr ⟨a, ha, he⟩,
    functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr hφ) hv, a, ha, he, hv⟩

theorem unaryQuotientLift_isFunction {A B φ : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : EquivalenceOn A R) (hφ : IsFunctionTriple A B φ)
    (hcompat : RespectsUnaryQuotient A B R φ) :
    IsFunctionTriple (quotientSet A R) B (unaryQuotientLift A B R φ) := by
  have hφM := TA_PRO_00014_mem_functionSpace_iff.mpr hφ
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro C hC
  obtain ⟨a, ha, rfl⟩ := mem_quotientSet_iff.mp hC
  obtain ⟨b, ⟨hb, hv⟩, _⟩ := functionValue_exists_unique hφM ha
  refine ⟨b, ⟨hb, a, ha, rfl, hv⟩, ?_⟩
  rintro y ⟨_, a', ha', he, hy⟩
  exact hcompat ((classOf_eq_iff hR ha' ha).mp he.symm) hy hv

/-- La igualdad de composición del manuscrito equivale a su ecuación
de valores, para cualquier candidata funcional. -/
theorem quotient_factor_iff_values {A B φ ψ : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (hφ : IsFunctionTriple A B φ) (hψ : IsFunctionTriple (quotientSet A R) B ψ) :
    composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ ↔
      ∀ a ∈ A, ∀ b : ZFSet.{u}, FunctionValue A B φ a b →
        FunctionValue (quotientSet A R) B ψ (classOf A R a) b := by
  have hψM := TA_PRO_00014_mem_functionSpace_iff.mpr hψ
  constructor
  · intro h a ha b hv
    rw [← h] at hv
    obtain ⟨C, _, hC, hψv⟩ := (composeTriple_value_iff ha hψ).mp hv
    exact (quotientProjection_value_iff.mp hC).2 ▸ hψv
  · intro h
    have hComp := composeTriple_isFunction (quotientProjection_isFunction A R) hψ
    apply (function_eq_iff_values (TA_PRO_00014_mem_functionSpace_iff.mpr hComp)
      (TA_PRO_00014_mem_functionSpace_iff.mpr hφ)).mpr
    intro a ha x y hx hy
    obtain ⟨C, hC, hProj, hψx⟩ := (composeTriple_value_iff ha hψ).mp hx
    have he := (quotientProjection_value_iff.mp hProj).2
    exact functionValue_unique hψM hC hψx (he.symm ▸ h a ha y hy)

/-- TA-THM-00005: existe un único triple ψ : A/R → B cuya composición
con la proyección canónica es el triple φ : A → B. -/
theorem TA_THM_00005_unary_quotient
    (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop) (φ : ZFSet.{u})
    (hR : EquivalenceOn A R) (hφ : IsFunctionTriple A B φ)
    (hcompat : RespectsUnaryQuotient A B R φ) :
    ∃! ψ : ZFSet.{u}, IsFunctionTriple (quotientSet A R) B ψ ∧
      composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ := by
  let g := unaryQuotientLift A B R φ
  have hg : IsFunctionTriple (quotientSet A R) B g := unaryQuotientLift_isFunction hR hφ hcompat
  have hgVals : ∀ a ∈ A, ∀ b : ZFSet.{u}, FunctionValue A B φ a b →
      FunctionValue (quotientSet A R) B g (classOf A R a) b :=
    fun a ha b hv => (unaryQuotientLift_value_iff hφ).mpr ⟨a, ha, rfl, hv⟩
  refine ⟨g, ⟨hg, (quotient_factor_iff_values hφ hg).mpr hgVals⟩, ?_⟩
  rintro ψ ⟨hψ, hEq⟩
  have hψVals := (quotient_factor_iff_values hφ hψ).mp hEq
  have hψM := TA_PRO_00014_mem_functionSpace_iff.mpr hψ
  have hgM := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  apply (function_eq_iff_values hψM hgM).mpr
  intro C hC x y hx hy
  obtain ⟨a, ha, hProj⟩ := (TA_PRO_00015_quotientProjection_surjective A R).2 C hC
  obtain ⟨b, ⟨_, hv⟩, _⟩ := functionValue_exists_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr hφ) ha
  have he := (quotientProjection_value_iff.mp hProj).2
  exact (functionValue_unique hψM hC hx (he.symm ▸ hψVals a ha b hv)).trans
    (functionValue_unique hgM hC (he.symm ▸ hgVals a ha b hv) hy)

end TratadoAnalisis.Foundations.UnaryQuotient
