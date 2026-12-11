import TratadoAnalisis.Dedekind.Chapter06Embedding
import TratadoAnalisis.Dedekind.Completeness

/-! La completación ordenada de los racionales sobre la incrustación canónica. -/

namespace TratadoAnalisis.Dedekind.Chapter07Completion

universe u

open TratadoAnalisis.AbstractCompleteness.Chapter04Completion
open TratadoAnalisis.AbstractCompleteness.Density0009 (IsOrderDenseSubsetManual)
open TratadoAnalisis.Dedekind.Addition (dedZero)
open TratadoAnalisis.Dedekind.Chapter05Embedding (dedekindEmbeddingImage)
open TratadoAnalisis.Dedekind.Chapter06Embedding (dedekindEmbedding_orderedFieldTriple)
open TratadoAnalisis.Dedekind.Definition (dedekindCutsTA DedLE)
open TratadoAnalisis.Dedekind.EmbeddingTriple (dedekindEmbeddingFunction)
open TratadoAnalisis.Dedekind.Field (CutAdd CutMul)
open TratadoAnalisis.Dedekind.Order (DedLT)
open TratadoAnalisis.Dedekind.Unit (dedOne)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Rationals.Construction (rationalsTA)

/-- §7.5.3. La completitud y el triple de la copia racional satisfacen la definición del capítulo 4. -/
theorem dedekind_rational_ordered_completion (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion (dedekindCutsTA : ZFSet.{u})
      dedZero dedOne CutAdd CutMul DedLE dedekindEmbeddingFunction :=
  ⟨complete_ordered_field em, dedekindEmbedding_orderedFieldTriple em⟩

/-- §7.5.4. La imagen conjuntista del mismo triple es densa. -/
theorem dedekind_embedding_image_dense (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderDenseSubsetManual (dedekindCutsTA : ZFSet.{u}) dedekindEmbeddingImage DedLE :=
  rationalOrderedCompletion_image_dense em (dedekind_rational_ordered_completion em)

/-- Un racional y el valor del triple en él testimonian la densidad. -/
theorem dedekind_embedding_between (em : ∀ p : Prop, p ∨ ¬p) {x y : ZFSet.{u}}
    (hx : x ∈ dedekindCutsTA) (hy : y ∈ dedekindCutsTA) (hxy : DedLT x y) :
    ∃ q ∈ rationalsTA, ∃ z ∈ dedekindCutsTA,
      FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q z ∧
      DedLT x z ∧ DedLT z y :=
  rationalOrderedCompletion_between em (dedekind_rational_ordered_completion em) hx hy hxy

end TratadoAnalisis.Dedekind.Chapter07Completion
