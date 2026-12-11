import TratadoAnalisis.Dedekind.Chapter06Multiplicative
import TratadoAnalisis.Dedekind.Chapter07Completion
import TratadoAnalisis.Dedekind.Chapter07CutPosition
import TratadoAnalisis.Dedekind.Chapter07Supremum
import TratadoAnalisis.Dedekind.SquareRoots

/-! Casos de uso del supremo, la completación y el cuadrado de α₂. -/

universe u

open TratadoAnalisis.AbstractCompleteness.Chapter04Completion
open TratadoAnalisis.AbstractCompleteness.Density0009 (IsOrderDenseSubsetManual)
open TratadoAnalisis.AbstractCompleteness.Manual0008 (IsSupremum IsUpperBound)
open TratadoAnalisis.Dedekind
open TratadoAnalisis.Dedekind.Addition (dedZero)
open TratadoAnalisis.Dedekind.Chapter05Embedding (dedekindEmbedding_value_iff)
open TratadoAnalisis.Dedekind.Chapter06Multiplicative (dedMul_value_iff)
open TratadoAnalisis.Dedekind.Chapter07Completion
open TratadoAnalisis.Dedekind.Chapter07CutPosition
open TratadoAnalisis.Dedekind.Chapter07Supremum
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.EmbeddingTriple (dedekindEmbeddingFunction)
open TratadoAnalisis.Dedekind.Field (CutAdd CutMul)
open TratadoAnalisis.Dedekind.Multiplication (dedMulFunction)
open TratadoAnalisis.Dedekind.Order (DedLT dedLE_antisymm dedLE_refl)
open TratadoAnalisis.Dedekind.RationalSection (TA_PRO_00080_rationalSection_mem)
open TratadoAnalisis.Dedekind.Unit (dedOne)
open TratadoAnalisis.Foundations.FunctionImage (functionImage)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Foundations.FunctionTriple (IsFunctionTriple)
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational)
open TratadoAnalisis.Rationals.Construction (rationalsTA)
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo (ratTwoTA ratTwoTA_mem_rationalsTA)

example : IsFunctionTriple (dedSupDomain : ZFSet.{u}) dedekindCutsTA dedSupFunction :=
  dedSupFunction_isTriple

/-- La evaluación recupera tanto la unión como la propiedad de supremo. -/
example {A s : ZFSet.{u}} (hv : FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A s) :
    s = ZFSet.sUnion A ∧ IsSupremum dedekindCutsTA A DedLE s :=
  ⟨(dedSupFunction_value_iff_union.mp hv).2, (dedSupFunction_value_iff_supremum.mp hv).2⟩

example {A : ZFSet.{u}} (hA : A ⊆ dedekindCutsTA) (hne : A ≠ ∅)
    (hb : ∃ b, IsUpperBound dedekindCutsTA A DedLE b) :
    FunctionValue dedSupDomain dedekindCutsTA dedSupFunction A (ZFSet.sUnion A) :=
  dedSupFunction_value_iff_union.mpr ⟨mem_dedSupDomain_iff.mpr ⟨hA, hne, hb⟩, rfl⟩

/-- Una familia con un único miembro alcanza ese miembro como supremo. -/
example {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    FunctionValue dedSupDomain dedekindCutsTA dedSupFunction ({α} : ZFSet.{u}) α := by
  have hA : ({α} : ZFSet.{u}) ⊆ dedekindCutsTA := by
    intro x hx
    rw [ZFSet.mem_singleton.mp hx]
    exact hα
  have hv := dedSupFunction_value_of_inhabited hA ⟨α, ZFSet.mem_singleton.mpr rfl⟩
    ⟨α, hα, fun x hx => by
      rw [ZFSet.mem_singleton.mp hx]
      exact dedLE_refl hα⟩
  have hu : ZFSet.sUnion ({α} : ZFSet.{u}) = α := by
    apply ZFSet.ext
    intro q
    constructor
    · intro hq
      obtain ⟨x, hx, hqx⟩ := ZFSet.mem_sUnion.mp hq
      simpa only [ZFSet.mem_singleton.mp hx] using hqx
    · intro hq
      exact ZFSet.mem_sUnion.mpr ⟨α, ZFSet.mem_singleton.mpr rfl, hq⟩
  rw [hu] at hv
  exact hv

example {s : ZFSet.{u}} : ¬ FunctionValue dedSupDomain dedekindCutsTA dedSupFunction ∅ s :=
  fun hv => (mem_dedSupDomain_iff.mp (dedSupFunction_value_iff_union.mp hv).1).2.1 rfl

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsRationalOrderedCompletion (dedekindCutsTA : ZFSet.{u})
      dedZero dedOne CutAdd CutMul DedLE dedekindEmbeddingFunction :=
  dedekind_rational_ordered_completion em

example (em : ∀ p : Prop, p ∨ ¬p) :
    IsOrderDenseSubsetManual (dedekindCutsTA : ZFSet.{u})
      (functionImage rationalsTA dedekindCutsTA dedekindEmbeddingFunction rationalsTA) DedLE :=
  dedekind_embedding_image_dense em

/-- El testigo denso es un racional que pertenece a la cortadura mayor. -/
example (em : ∀ p : Prop, p ∨ ¬p) {x y : ZFSet.{u}}
    (hx : x ∈ dedekindCutsTA) (hy : y ∈ dedekindCutsTA) (hxy : DedLT x y) :
    ∃ q ∈ rationalsTA, q ∈ y ∧ q ∉ x := by
  obtain ⟨q, hq, z, _, hv, hxz, hzy⟩ := dedekind_embedding_between em hx hy hxy
  refine ⟨q, hq, (cut_mem_iff_dedekindEmbedding_lt em hy hv).mpr hzy, ?_⟩
  intro hqx
  exact hxz.2 (dedLE_antisymm hxz.1 (dedekindEmbedding_lt_of_cut_mem hx hv hqx).1)

example : FunctionValue (rationalsTA : ZFSet.{u}) dedekindCutsTA dedekindEmbeddingFunction
    ratTwoTA (rationalSection ratTwoTA) :=
  dedekindEmbedding_value_iff.mpr ⟨ratTwoTA_mem_rationalsTA, rfl⟩

/-- El enunciado histórico de raíz única expresado íntegramente por los triples. -/
example (em : ∀ p : Prop, p ∨ ¬p) {two : ZFSet.{u}}
    (htwo : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction ratTwoTA two) :
    ∃! α : ZFSet.{u}, DedLT dedZero α ∧
      FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
        dedekindCutsTA dedMulFunction (ZFSet.pair α α) two := by
  obtain ⟨h2Q, rfl⟩ := dedekindEmbedding_value_iff.mp htwo
  obtain ⟨r, ⟨hr, hpos, hsq⟩, huniq⟩ := positive_square_two_exists_unique.{u} em
  refine ⟨r, ⟨hpos, dedMul_value_iff.mpr ⟨hr, hr, TA_PRO_00080_rationalSection_mem h2Q, hsq.symm⟩⟩, ?_⟩
  rintro b ⟨hbpos, hbm⟩
  obtain ⟨hb, _, _, hbmul⟩ := dedMul_value_iff.mp hbm
  exact huniq b ⟨hb, hbpos, hbmul.symm⟩

example (em : ∀ p : Prop, p ∨ ¬p) {two : ZFSet.{u}}
    (htwo : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction ratTwoTA two) :
    DedLT dedZero (alphaTwoCut : ZFSet.{u}) ∧
      FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
        dedekindCutsTA dedMulFunction (ZFSet.pair alphaTwoCut alphaTwoCut) two := by
  obtain ⟨h2Q, rfl⟩ := dedekindEmbedding_value_iff.mp htwo
  obtain ⟨hα, hpos, hsq, _⟩ := alphaTwo_positive_irrational_square_two.{u} em
  exact ⟨hpos, dedMul_value_iff.mpr ⟨hα, hα, TA_PRO_00080_rationalSection_mem h2Q, hsq.symm⟩⟩


#print axioms TratadoAnalisis.Dedekind.Chapter07Completion.dedekind_rational_ordered_completion
#print axioms TratadoAnalisis.Dedekind.Chapter07Completion.dedekind_embedding_image_dense
#print axioms TratadoAnalisis.Dedekind.Chapter07Completion.dedekind_embedding_between

#print axioms TratadoAnalisis.Dedekind.Chapter07CutPosition.dedekindEmbedding_lt_of_cut_mem
#print axioms TratadoAnalisis.Dedekind.Chapter07CutPosition.cut_mem_iff_dedekindEmbedding_lt

#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupDomain
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.mem_dedSupDomain_iff
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.mem_dedSupDomain_iff_inhabited
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupUnion_mem_cuts
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupUnion_isSupremum
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupGraph
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupFunction
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupFunction_isTriple
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupFunction_value_iff_union
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupFunction_value_iff_supremum
#print axioms TratadoAnalisis.Dedekind.Chapter07Supremum.dedSupFunction_value_of_inhabited
