import TratadoAnalisis.Foundations.BinaryQuotient
import TratadoAnalisis.Rationals.Chapter03Embedding
import TratadoAnalisis.Rationals.Chapter03Operations
import TratadoAnalisis.Rationals.Chapter03Parity

/-! Cotejo de la representación y auditoría de las firmas nuevas del capítulo 3. -/

universe u

open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Rationals.IntegerPrep
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Field
open TratadoAnalisis.Rationals.Division
open TratadoAnalisis.Rationals.NatEmbedding
open TratadoAnalisis.Rationals.IrrationalityPrep
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo
open TratadoAnalisis.Rationals.Chapter03Embedding
open TratadoAnalisis.Rationals.Chapter03Operations
open TratadoAnalisis.Rationals.Chapter03Parity

example : (rationalsTA : ZFSet.{u}) = quotientSet ratDomain ratRel := rfl

/-- El segundo numeral se conserva al evaluar la composición como triple. -/
example :
    FunctionValue omegaTA rationalsTA
      (composeTriple omegaTA integersTA rationalsTA ratEmbedTriple intEmbedTriple)
      (natTwoTA : ZFSet.{u}) ratTwoTA := by
  apply (composeTriple_value_iff natTwoTA_mem_omegaTA ratEmbedTriple_isFunction).mpr
  exact ⟨intTwoTA, intTwoTA_mem_integersTA, intEmbedTriple_value_iff_graph.mpr natTwoTA_intEmbed,
    ratEmbedTriple_value_iff_graph.mpr intTwoTA_ratEmbed⟩

/-- La división por la imagen de un entero no nulo recupera la clase del par. -/
example {a b : ZFSet.{u}} (ha : a ∈ integersTA) (hb : b ∈ intNonzeroTA) :
    RatDiv (ratClass (ZFSet.pair a intOne)) (ratClass (ZFSet.pair b intOne))
      (ratClass (ZFSet.pair a b)) :=
  (ratDiv_embedded_ints hb (ratEmbedTriple_value_iff_graph.mp
    (ratEmbedTriple_value_iff.mpr ⟨ha, rfl⟩)) (ratEmbedTriple_value_iff_graph.mp
    (ratEmbedTriple_value_iff.mpr ⟨(mem_intNonzeroTA_iff.mp hb).1, rfl⟩))).2

/-- La exclusión de ambas paridades se aplica al portador conjuntista. -/
example {n : ZFSet.{u}} (hn : n ∈ omegaTA) (he : EvenOmegaTA n) : ¬ OddOmegaTA n :=
  fun ho => (omegaTA_parity_dichotomy hn).2 ⟨he, ho⟩

#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_isFunction
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_value_iff_graph
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_value_iff
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_injective
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_zero
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_one
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_add
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_mul
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_neg
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.ratEmbedTriple_le_iff
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_value_iff_graph
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_value_iff
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_eq_compose
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_injective
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_zero
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_one
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_add
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_mul
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.natRatEmbed_le_iff
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.RationalArchimedean
#print axioms TratadoAnalisis.Rationals.Chapter03Embedding.rational_archimedean

#print axioms TratadoAnalisis.Rationals.Chapter03Operations.ratAdd_triple_exists_unique
#print axioms TratadoAnalisis.Rationals.Chapter03Operations.ratNeg_triple_exists_unique
#print axioms TratadoAnalisis.Rationals.Chapter03Operations.ratMul_triple_exists_unique
#print axioms TratadoAnalisis.Rationals.Chapter03Operations.ratInv_triple_exists_unique
#print axioms TratadoAnalisis.Rationals.Chapter03Operations.ratDiv_embedded_ints
#print axioms TratadoAnalisis.Rationals.Chapter03Operations.rat_positive_denominator

#print axioms TratadoAnalisis.Rationals.Chapter03Parity.evenOmegaTA_iff_graph
#print axioms TratadoAnalisis.Rationals.Chapter03Parity.oddOmegaTA_iff_graph
#print axioms TratadoAnalisis.Rationals.Chapter03Parity.omegaTA_parity_dichotomy
#print axioms TratadoAnalisis.Rationals.Chapter03Parity.omegaTA_even_square_implies_even
#print axioms TratadoAnalisis.Rationals.Chapter03Parity.natTwoTA_eq_succ_one
#print axioms TratadoAnalisis.Rationals.Chapter03Parity.natTwoTA_add_one_one
