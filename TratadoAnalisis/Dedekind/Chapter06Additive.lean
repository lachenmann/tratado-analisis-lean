import TratadoAnalisis.Dedekind.AdditiveGroup
import TratadoAnalisis.Dedekind.Chapter05Embedding

/-! Evaluación de los triples aditivos e identidades sobre la copia racional. -/

namespace TratadoAnalisis.Dedekind.Chapter06Additive

universe u

open TratadoAnalisis.Dedekind.Addition
open TratadoAnalisis.Dedekind.AdditiveGroup
open TratadoAnalisis.Dedekind.Chapter05Embedding (dedekindEmbedding_value_iff)
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.EmbeddingTriple (dedekindEmbeddingFunction)
open TratadoAnalisis.Dedekind.Negation
open TratadoAnalisis.Dedekind.RationalSection (TA_PRO_00080_rationalSection_mem)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue functionValue_iff_graph)
open TratadoAnalisis.Naturals.Recursion (cartesianProductFoundational funcFoundational_value_mem)
open TratadoAnalisis.Rationals.Additive (ratAddGraph_isFunc ratNegGraph_isFunc
  ratZero ratZero_mem_rationalsTA)
open TratadoAnalisis.Rationals.Algebra (RatAdd RatNeg)
open TratadoAnalisis.Rationals.Construction (rationalsTA)
open TratadoAnalisis.Rationals.Signs (RatSub)

/-- Evaluación del triple de adición en el producto cartesiano de las cortaduras. -/
theorem dedAdd_value_iff {α β γ : ZFSet.{u}} :
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedAddFunction (ZFSet.pair α β) γ ↔
    α ∈ dedekindCutsTA ∧ β ∈ dedekindCutsTA ∧
      γ ∈ dedekindCutsTA ∧ γ = dedAdd α β := by
  unfold dedAddFunction
  exact (functionValue_iff_graph rfl).trans mem_dedAddGraph_iff

/-- Evaluación del triple de opuesto en el mismo portador de cortaduras. -/
theorem dedNeg_value_iff {α β : ZFSet.{u}} :
    FunctionValue dedekindCutsTA dedekindCutsTA dedNegFunction α β ↔
    α ∈ dedekindCutsTA ∧ β ∈ dedekindCutsTA ∧ β = dedNeg α := by
  unfold dedNegFunction
  exact (functionValue_iff_graph rfl).trans mem_dedNegGraph_iff

/-- Evaluación del triple de sustracción en el producto cartesiano de las cortaduras. -/
theorem dedSub_value_iff {α β γ : ZFSet.{u}} :
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedSubFunction (ZFSet.pair α β) γ ↔
    α ∈ dedekindCutsTA ∧ β ∈ dedekindCutsTA ∧
      γ ∈ dedekindCutsTA ∧ γ = dedSub α β := by
  unfold dedSubFunction
  exact (functionValue_iff_graph rfl).trans mem_dedSubGraph_iff

/-- La suma racional y la suma de sus imágenes tienen el mismo valor en las cortaduras. -/
theorem dedekindEmbedding_add_value_iff {p q r α β γ : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β)
    (hs : RatAdd p q r) :
    FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction r γ ↔
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedAddFunction (ZFSet.pair α β) γ := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, rfl⟩ := dedekindEmbedding_value_iff.mp hq
  have hrQ := funcFoundational_value_mem ratAddGraph_isFunc hs
  have hEq := TA_PRO_00085_rationalSection_add hpQ hqQ hs
  rw [dedekindEmbedding_value_iff, dedAdd_value_iff, ← hEq]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨TA_PRO_00080_rationalSection_mem hpQ, TA_PRO_00080_rationalSection_mem hqQ,
      TA_PRO_00080_rationalSection_mem hrQ, rfl⟩
  · rintro ⟨_, _, _, he⟩
    exact ⟨hrQ, he⟩

/-- El triple canónico envía el cero racional al cero de Dedekind. -/
theorem dedekindEmbedding_zero_value :
    FunctionValue (rationalsTA : ZFSet.{u}) dedekindCutsTA dedekindEmbeddingFunction
      ratZero dedZero :=
  dedekindEmbedding_value_iff.mpr ⟨ratZero_mem_rationalsTA, TA_COR_00018_embedding_zero.symm⟩

/-- El opuesto racional y el opuesto de su imagen tienen el mismo valor en las cortaduras. -/
theorem dedekindEmbedding_neg_value_iff {p np α β : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hn : RatNeg p np) :
    FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction np β ↔
    FunctionValue dedekindCutsTA dedekindCutsTA dedNegFunction α β := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  have hnpQ := funcFoundational_value_mem ratNegGraph_isFunc hn
  rw [dedekindEmbedding_value_iff, dedNeg_value_iff, TA_COR_00019_rationalSection_neg hpQ hn]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨TA_PRO_00080_rationalSection_mem hpQ, TA_PRO_00080_rationalSection_mem hnpQ, rfl⟩
  · rintro ⟨_, _, he⟩
    exact ⟨hnpQ, he⟩

/-- La diferencia racional y la de sus imágenes tienen el mismo valor en las cortaduras. -/
theorem dedekindEmbedding_sub_value_iff {p q r α β γ : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β)
    (hs : RatSub p q r) :
    FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction r γ ↔
    FunctionValue (cartesianProductFoundational dedekindCutsTA dedekindCutsTA)
      dedekindCutsTA dedSubFunction (ZFSet.pair α β) γ := by
  obtain ⟨hpQ, rfl⟩ := dedekindEmbedding_value_iff.mp hp
  obtain ⟨hqQ, rfl⟩ := dedekindEmbedding_value_iff.mp hq
  have hrQ : r ∈ rationalsTA := by
    obtain ⟨_, _, hadd⟩ := hs
    exact funcFoundational_value_mem ratAddGraph_isFunc hadd
  have hEq := TA_COR_00021_rationalSection_sub hpQ hqQ hs
  rw [dedekindEmbedding_value_iff, dedSub_value_iff, ← hEq]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨TA_PRO_00080_rationalSection_mem hpQ, TA_PRO_00080_rationalSection_mem hqQ,
      TA_PRO_00080_rationalSection_mem hrQ, rfl⟩
  · rintro ⟨_, _, _, he⟩
    exact ⟨hrQ, he⟩

end TratadoAnalisis.Dedekind.Chapter06Additive
