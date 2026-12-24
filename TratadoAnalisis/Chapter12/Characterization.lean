import TratadoAnalisis.Chapter12.Uniqueness

/-! §12.8. Existencia, caracterización de las completaciones y recuperación
del isomorfismo de §11.9.4. Los cuerpos concretos conservan los grafos y
portadores del tratado, incluidos los dos triples racionales originales. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.Construction Dedekind.Definition
open Foundations.FunctionInverse Foundations.FunctionImage Foundations.FunctionComposition
open Comparison
open Cauchy Cauchy.CauchySequences Cauchy.Chapter09Field Cauchy.Chapter09Order
open Cauchy.Chapter09Quotient Cauchy.Chapter10Completion
open Dedekind.Addition Dedekind.EmbeddingTriple Dedekind.Field
open Dedekind.Unit Dedekind.Chapter07Completion

noncomputable section

variable (em : ∀ p : Prop, p ∨ ¬p)

def dedekindData : OrderedFieldData.{u} :=
  ⟨dedekindCutsTA, dedZero, dedOne, CutAdd, CutMul, DedLE,
    (dedekind_rational_ordered_completion em).1.1⟩

def cauchyData : OrderedFieldData.{u} :=
  ⟨cauchyQuotientTA, CauchyQuotient.zero.val, CauchyQuotient.one.val, CauchyAdd, CauchyMul, CauchyLE,
    (cauchy_rational_ordered_completion em).1.1⟩

theorem dedekind_completion : Completion (dedekindData.{u} em) dedekindEmbeddingFunction :=
  dedekind_rational_ordered_completion em

theorem cauchy_completion : Completion (cauchyData.{u} em) rationalEmbeddingFunction :=
  cauchy_rational_ordered_completion em

/-- §12.8.1. Un modelo concreto y el único triple de cada completación a ese modelo. -/
theorem characterization :
    Completion (dedekindData.{u} em) dedekindEmbeddingFunction ∧
    ∀ (E : OrderedFieldData.{u}) (ι : ZFSet.{u}), Completion E ι →
      (∃! t, IsoOver E (dedekindData em) ι dedekindEmbeddingFunction t) ∧
      ∀ t, IsoOver E (dedekindData em) ι dedekindEmbeddingFunction t ↔
        t = transport E (dedekindData em) := by
  refine ⟨dedekind_completion em, ?_⟩
  intro E ι h
  exact ⟨unique_isomorphism em h (dedekind_completion em),
    fun _ => isomorphism_iff_transport em h (dedekind_completion em)⟩

/-- §12.8.2. Basta la completitud. La copia racional y la arquimedianidad son conclusiones. -/
theorem complete_field_characterization {E : OrderedFieldData.{u}} (h : Complete E) :
    Completion E (rationalCopy E) ∧ Arch E ∧
    ∃! t, IsoOver E (dedekindData em) (rationalCopy E) dedekindEmbeddingFunction t :=
  ⟨canonical_completion h, complete_arch em h,
    (characterization em).2 E _ (canonical_completion h) |>.1⟩

/-- §12.8.3. Igualdad de triples, obtenida por unicidad y no por una
identificación definicional de las dos construcciones. -/
theorem phi_eq_transport :
    phiFunction.{u} = transport (cauchyData em) (dedekindData em) := by
  obtain ⟨hc, hd, hi, hr⟩ := canonical_isomorphism.{u} em
  exact (isomorphism_iff_transport em (E := cauchyData em) (F := dedekindData em)
    hc hd).mp ⟨hi, hr⟩

end

end TratadoAnalisis.Chapter12
