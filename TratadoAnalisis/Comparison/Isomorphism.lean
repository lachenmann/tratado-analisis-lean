import TratadoAnalisis.Comparison.Multiplication
import TratadoAnalisis.Comparison.Order
import TratadoAnalisis.Comparison.Rationals
import TratadoAnalisis.Comparison.Surjectivity
import TratadoAnalisis.Dedekind.Chapter07Completion

/-! §§11.7.7 y 11.9. El isomorfismo y la inversa sobre los triples originales. -/

namespace TratadoAnalisis.Comparison

universe u

open AbstractCompleteness.Chapter04Completion
open Cauchy Cauchy.CauchySequences Cauchy.Chapter09Field Cauchy.Chapter09Order
open Cauchy.Chapter09Quotient Cauchy.Chapter10Completion
open Dedekind.Addition Dedekind.Definition Dedekind.EmbeddingTriple Dedekind.Field
open Dedekind.Unit Dedekind.Chapter07Completion
open Foundations.FunctionSpace Foundations.FunctionComposition Foundations.FunctionInverse
open Foundations.UnaryQuotient Rationals.Construction

theorem phiFunction_bijective (em : ∀ p : Prop, p ∨ ¬p) :
    BijectiveTriple cauchyQuotientTA dedekindCutsTA phiFunction.{u} :=
  ⟨phiFunction_injective em, phiFunction_surjective em⟩

/-- §11.9.1. Las dos condiciones se refieren al mismo triple. -/
def IsOrderedFieldIsomorphismTriple (F E zeroF oneF zeroE oneE : ZFSet.{u})
    (addF mulF addE mulE : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (leF leE : ZFSet.{u} → ZFSet.{u} → Prop) (f : ZFSet.{u}) : Prop :=
  IsOrderedFieldEmbeddingTriple F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE f ∧
    BijectiveTriple F E f

theorem isomorphism_iff_surjective {F E zeroF oneF zeroE oneE f : ZFSet.{u}}
    {addF mulF addE mulE : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {leF leE : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : IsOrderedFieldEmbeddingTriple F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE f) :
    IsOrderedFieldIsomorphismTriple F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE f ↔
      SurjectiveTriple F E f :=
  ⟨fun hi => hi.2.2, fun hs => ⟨h, h.2.2.1, hs⟩⟩

/-- §11.9.2. Se invierte el grafo de la biyección. -/
def phiInverse (em : ∀ p : Prop, p ∨ ¬p) : ZFSet.{u} :=
  inverseTriple cauchyQuotientTA dedekindCutsTA phiFunction (phiFunction_bijective em)

theorem phiInverse_isTwoSided (em : ∀ p : Prop, p ∨ ¬p) :
    IsTwoSidedInverse cauchyQuotientTA dedekindCutsTA phiFunction (phiInverse.{u} em) :=
  inverseTriple_isTwoSided (phiFunction_bijective em)

theorem phiInverse_existsUnique (em : ∀ p : Prop, p ∨ ¬p) :
    ∃! g : ZFSet.{u}, IsTwoSidedInverse cauchyQuotientTA dedekindCutsTA phiFunction g :=
  (TA_THM_00004_bijective_iff_existsUnique_inverse (phiFunction_isFunction em)).mp
    (phiFunction_bijective em)

/-- §11.9.3. La inversa en cada cortadura es la clase de su sucesión de frontera. -/
theorem phiInverse_value_iff (em : ∀ p : Prop, p ∨ ¬p) {α x : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) :
    FunctionValue dedekindCutsTA cauchyQuotientTA (phiInverse em) α x ↔
      x = cauchyClass ⟨seqD α, seqD_mem_cauchySequences em hα⟩ := by
  let a : RationalCauchySequence := ⟨seqD α, seqD_mem_cauchySequences em hα⟩
  have hv : FunctionValue dedekindCutsTA cauchyQuotientTA (phiInverse em) α (cauchyClass a) :=
    (inverseTriple_value_iff (phiFunction_bijective em)).mpr
      ((phiFunction_value_iff em (CauchyQuotient.ofSequence a)).mpr (phi_seqD em hα).symm)
  exact ⟨fun hx => functionValue_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr (phiInverse_isTwoSided em).1) hα hx hv,
    fun he => he.symm ▸ hv⟩

/-- El codominio de la selección se restringe a las sucesiones de Cauchy antes de proyectar. -/
theorem phiInverse_eq_compose (em : ∀ p : Prop, p ∨ ¬p) :
    phiInverse.{u} em =
      composeTriple dedekindCutsTA cauchySequences cauchyQuotientTA cauchyProjection seqDRestricted := by
  have hp := cauchyProjection_surjective.{u}.1
  have hc := composeTriple_isFunction (seqDRestricted_isFunction em) hp
  apply (function_eq_iff_values (TA_PRO_00014_mem_functionSpace_iff.mpr
    (phiInverse_isTwoSided em).1) (TA_PRO_00014_mem_functionSpace_iff.mpr hc)).mpr
  intro α hα x y hx hy
  obtain ⟨s, hs, hv, hw⟩ := (composeTriple_value_iff hα hp).mp hy
  obtain rfl := (seqDRestricted_value_iff em hα).mp hv
  exact ((phiInverse_value_iff em hα).mp hx).trans ((cauchyProjection_value_iff ⟨_, hs⟩).mp hw).symm

theorem phiFunction_orderedFieldEmbedding (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderedFieldEmbeddingTriple cauchyQuotientTA.{u} dedekindCutsTA
      CauchyQuotient.zero.val CauchyQuotient.one.val dedZero dedOne
      CauchyAdd CauchyMul CutAdd CutMul CauchyLE DedLE phiFunction := by
  refine ⟨cauchyOrderedField em, Dedekind.OrderedField.TA_THM_00054_dedekind_orderedField em,
    phiFunction_injective em, (phiFunction_value_iff em 0).mpr (phi_zero em).symm,
    (phiFunction_value_iff em 1).mpr (phi_one em).symm, ?_, ?_, ?_⟩
  · intro a b c x y z ha hb hc hsum
    let l : CauchyQuotient := ⟨a, phiFunction_domain ha⟩
    let r : CauchyQuotient := ⟨b, phiFunction_domain hb⟩
    obtain rfl := (cauchyAddFunction_value_iff l r).mp hsum
    rw [(phiFunction_value_iff em l).mp ha, (phiFunction_value_iff em r).mp hb,
      (phiFunction_value_iff em (l + r)).mp hc]
    exact phi_add em l r
  · intro a b c x y z ha hb hc hprod
    let l : CauchyQuotient := ⟨a, phiFunction_domain ha⟩
    let r : CauchyQuotient := ⟨b, phiFunction_domain hb⟩
    obtain rfl := (cauchyMulFunction_value_iff l r).mp hprod
    rw [(phiFunction_value_iff em l).mp ha, (phiFunction_value_iff em r).mp hb,
      (phiFunction_value_iff em (l * r)).mp hc]
    exact phi_mul em l r
  · intro a b x y ha hb
    let l : CauchyQuotient := ⟨a, phiFunction_domain ha⟩
    let r : CauchyQuotient := ⟨b, phiFunction_domain hb⟩
    rw [(phiFunction_value_iff em l).mp ha, (phiFunction_value_iff em r).mp hb]
    exact (cauchyOrder_iff l r).trans (phi_le_iff em l r)

theorem phiFunction_isomorphism (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderedFieldIsomorphismTriple cauchyQuotientTA.{u} dedekindCutsTA
      CauchyQuotient.zero.val CauchyQuotient.one.val dedZero dedOne
      CauchyAdd CauchyMul CutAdd CutMul CauchyLE DedLE phiFunction :=
  ⟨phiFunction_orderedFieldEmbedding em, phiFunction_bijective em⟩

/-- §11.9.4. Las dos completaciones de §4.8.2 y el isomorfismo que fija ℚ. -/
theorem canonical_isomorphism (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion cauchyQuotientTA.{u} CauchyQuotient.zero.val
      CauchyQuotient.one.val CauchyAdd CauchyMul CauchyLE rationalEmbeddingFunction ∧
    IsRationalOrderedCompletion dedekindCutsTA.{u} dedZero dedOne
      CutAdd CutMul DedLE dedekindEmbeddingFunction ∧
    IsOrderedFieldIsomorphismTriple cauchyQuotientTA.{u} dedekindCutsTA
      CauchyQuotient.zero.val CauchyQuotient.one.val dedZero dedOne
      CauchyAdd CauchyMul CutAdd CutMul CauchyLE DedLE phiFunction ∧
    composeTriple rationalsTA cauchyQuotientTA dedekindCutsTA phiFunction.{u}
      rationalEmbeddingFunction = dedekindEmbeddingFunction :=
  ⟨cauchy_rational_ordered_completion em, dedekind_rational_ordered_completion em,
    phiFunction_isomorphism em, phi_compose_rationalEmbedding em⟩

end TratadoAnalisis.Comparison
