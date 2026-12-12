import TratadoAnalisis.Cauchy.Chapter10Completion
import TratadoAnalisis.Cauchy.Density

/-! §10.6.2. Aplicación de §4.8.3 después de la prueba de completitud.
La demostración directa por el punto medio permanece en `Density`. -/

namespace TratadoAnalisis.Cauchy.Chapter10Density

universe u

open Chapter09Field Chapter10Completion
open AbstractCompleteness.Chapter04Completion AbstractCompleteness.Density0009
open AbstractCompleteness.Manual0008 Foundations.FunctionImage Foundations.FunctionSpace
open Rationals.Construction

theorem cauchy_embedding_image_dense (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderDenseSubsetManual cauchyQuotientTA.{u}
      (functionImage rationalsTA cauchyQuotientTA rationalEmbeddingFunction rationalsTA) CauchyLE :=
  rationalOrderedCompletion_image_dense em (cauchy_rational_ordered_completion em)

theorem cauchy_embedding_between (em : ∀ p : Prop, p ∨ ¬p) {x y : ZFSet.{u}}
    (hx : x ∈ cauchyQuotientTA) (hy : y ∈ cauchyQuotientTA)
    (hxy : StrictFromLeManual CauchyLE x y) :
    ∃ q ∈ rationalsTA, ∃ z ∈ cauchyQuotientTA,
      FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction q z ∧
      StrictFromLeManual CauchyLE x z ∧ StrictFromLeManual CauchyLE z y :=
  rationalOrderedCompletion_between em (cauchy_rational_ordered_completion em) hx hy hxy

end TratadoAnalisis.Cauchy.Chapter10Density
