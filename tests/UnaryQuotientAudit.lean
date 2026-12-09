import TratadoAnalisis.Foundations.UnaryQuotient

/-! Cotejo de §§0.6.4–5 y §§0.6.13–15. -/

universe u

open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Foundations.UnaryQuotient

section

variable (A B : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)

example :
    IsFunctionTriple A (quotientSet A R) (quotientProjection A R) ∧
      ∀ C ∈ quotientSet A R, ∃ a ∈ A,
        FunctionValue A (quotientSet A R) (quotientProjection A R) a C :=
  TA_PRO_00015_quotientProjection_surjective A R

variable (φ : ZFSet.{u}) (hφ : IsFunctionTriple A B φ)

/- Se coteja el enunciado editorial con igualdad de funciones, no solo
la existencia de un grafo que coincide sobre los representantes. -/
example (hR : EquivalenceOn A R) (hcompat : RespectsUnaryQuotient A B R φ) :
    ∃! ψ : ZFSet.{u}, IsFunctionTriple (quotientSet A R) B ψ ∧
      composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ :=
  TA_THM_00005_unary_quotient A B R φ hR hφ hcompat

example (ψ : ZFSet.{u}) (hψ : IsFunctionTriple (quotientSet A R) B ψ) :
    composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ ↔
      ∀ a ∈ A, ∀ b : ZFSet.{u}, FunctionValue A B φ a b →
        FunctionValue (quotientSet A R) B ψ (classOf A R a) b :=
  quotient_factor_iff_values hφ hψ

end

/- Una relación que identifica todos los elementos admite el descenso
de una función constante, sin exigir que el portador sea habitado. -/
example (A b : ZFSet.{u}) :
    let B : ZFSet.{u} := {b}
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun _ _ => True
    let φ := functionOfRelation A B (fun _ y => y = b)
    ∃! ψ : ZFSet.{u}, IsFunctionTriple (quotientSet A R) B ψ ∧
      composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ := by
  intro B R φ
  have hb : b ∈ B := ZFSet.mem_singleton.mpr rfl
  have hφ : IsFunctionTriple A B φ := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro a _
    exact ⟨b, ⟨hb, rfl⟩, fun y hy => hy.2⟩
  have hR : EquivalenceOn A R :=
    ⟨fun _ => True.intro, fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩
  apply TA_THM_00005_unary_quotient A B R φ hR hφ
  intro a a' y y' _ hy hy'
  exact ((functionOfRelation_value_iff.mp hy).2.2).trans
    ((functionOfRelation_value_iff.mp hy').2.2).symm

/- El caso vacío no requiere ningún valor en el codominio. -/
example (B : ZFSet.{u}) :
    let A : ZFSet.{u} := ∅
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun _ _ => False
    let φ := functionOfRelation A B (fun _ _ => False)
    ∃! ψ : ZFSet.{u}, IsFunctionTriple (quotientSet A R) B ψ ∧
      composeTriple A (quotientSet A R) B ψ (quotientProjection A R) = φ := by
  intro A R φ
  have hR : EquivalenceOn A R := by
    refine ⟨?_, fun _ _ h => h, fun _ _ _ h _ => h⟩
    intro a ha
    exact (ZFSet.notMem_empty a ha).elim
  have hφ : IsFunctionTriple A B φ := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro a ha
    exact (ZFSet.notMem_empty a ha).elim
  apply TA_THM_00005_unary_quotient A B R φ hR hφ
  intro a a' b b' h _ _
  exact h.elim

#print axioms identityTriple
#print axioms identityTriple_isFunction
#print axioms identityTriple_value_iff
#print axioms composeTriple
#print axioms composeTriple_isFunction
#print axioms composeTriple_value_iff
#print axioms composeTriple_graph_iff
#print axioms TA_PRO_00012_compose_assoc
#print axioms TA_PRO_00012_compose_identity
#print axioms quotientProjection
#print axioms quotientProjection_isFunction
#print axioms quotientProjection_value_iff
#print axioms SurjectiveTriple
#print axioms TA_PRO_00015_quotientProjection_surjective
#print axioms RespectsUnaryQuotient
#print axioms unaryQuotientRule
#print axioms unaryQuotientLift
#print axioms unaryQuotientLift_value_iff
#print axioms unaryQuotientLift_isFunction
#print axioms quotient_factor_iff_values
#print axioms TA_THM_00005_unary_quotient
