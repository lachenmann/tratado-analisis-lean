import TratadoAnalisis.Cauchy.BisectionCompletion

/-! Completación ordenada del cociente existente, en el sentido de la Definición 4.8.2.
La interfaz abstracta histórica importa Dedekind.FieldPredicates. Aquí se formulan
sus dos obligaciones mediante la API de Cauchy: codominio completo e incrustación ordenada. -/
namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Recursion
open Rationals.Construction Rationals.Additive Rationals.Multiplicative
open Rationals.Algebra Rationals.OrderDefinition

/-- Leyes de la incrustación racional existente, incluido su grafo conjuntista. -/
def RationalEmbeddingLaws : Prop :=
    IsFuncFoundational rationalsTA cauchyQuotientTA (rationalEmbeddingGraph : ZFSet.{u}) ∧
    (∀ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      ZFSet.pair q (rationalEmbedding q hq).val ∈ rationalEmbeddingGraph) ∧
    (∀ (q r : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA),
      rationalEmbedding q hq = rationalEmbedding r hr → q = r) ∧
    rationalEmbedding (ratZero : ZFSet.{u}) ratZero_mem_rationalsTA = CauchyQuotient.zero ∧
    rationalEmbedding (ratOne : ZFSet.{u}) ratOne_mem_rationalsTA = CauchyQuotient.one ∧
    (∀ (q r s : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA),
      RatAdd q r s → (rationalEmbedding q hq).add (rationalEmbedding r hr) = rationalEmbedding s hs) ∧
    (∀ (q r s : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA),
      RatMul q r s → (rationalEmbedding q hq).mul (rationalEmbedding r hr) = rationalEmbedding s hs) ∧
    (∀ (q r : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA),
      RatLE q r ↔ (rationalEmbedding q hq).le (rationalEmbedding r hr))

theorem rationalEmbedding_laws (em : ∀ p : Prop, p ∨ ¬p) : RationalEmbeddingLaws.{u} :=
  (rationalEmbedding_ordered_field em).2

/-- Definición 4.8.2: codominio ordenado completo e incrustación ordenada de los racionales.
La densidad se demuestra como consecuencia en el módulo siguiente. -/
def IsCauchyOrderedCompletion : Prop :=
  CauchyQuotient.CompleteOrderedFieldLaws.{u} ∧ RationalEmbeddingLaws.{u}

theorem cauchy_ordered_completion (em : ∀ p : Prop, p ∨ ¬p) : IsCauchyOrderedCompletion.{u} :=
  ⟨CauchyQuotient.complete_ordered_field_package em, rationalEmbedding_laws em⟩


end TratadoAnalisis.Cauchy
