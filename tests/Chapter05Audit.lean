import TratadoAnalisis.Dedekind.Chapter05AlphaTwo
import TratadoAnalisis.Dedekind.Chapter05Embedding
import TratadoAnalisis.Dedekind.Chapter05RationalSection

/-! Casos de uso de las firmas conjuntistas y de la decisión sobre nombres racionales. -/

universe u

open TratadoAnalisis.Dedekind.AlphaTwo
open TratadoAnalisis.Dedekind.Chapter05AlphaTwo
open TratadoAnalisis.Dedekind.Chapter05Embedding
open TratadoAnalisis.Dedekind.Chapter05RationalSection
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Dedekind.EmbeddingTriple
open TratadoAnalisis.Dedekind.Order
open TratadoAnalisis.Foundations.FunctionImage
open TratadoAnalisis.Foundations.FunctionInverse
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Integers.Construction (TA_PRO_00038_natEncode_class_eq_iff)
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Rationals.Additive (ratZero ratZero_mem_rationalsTA)
open TratadoAnalisis.Rationals.Algebra (TA_PRO_00059_ratZero_ne_one)
open TratadoAnalisis.Rationals.Archimedean (TA_THM_00031_rational_archimedean_graph)
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.Multiplicative (ratOne ratOne_mem_rationalsTA)
open TratadoAnalisis.Rationals.OrderDefinition (RatLE mem_ratOrderRel_iff)
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

example : ∃ D : ZFSet.{u}, ∀ α : ZFSet.{u}, α ∈ D ↔ IsDedekindCut α :=
  ⟨dedekindCutsTA, fun _ => TA_PRO_00079_mem_dedekindCuts_iff⟩

/-- ℚ también carece de máximo, aunque la condición de propiedad lo excluye. -/
example (q : ZFSet.{u}) (hq : q ∈ rationalsTA) : ∃ r ∈ rationalsTA, RatLT q r := by
  obtain ⟨_, _, r, _, hqr⟩ := TA_THM_00031_rational_archimedean_graph hq
  exact ⟨r, (mem_ratOrderRel_iff.mp hqr.1).2.1, hqr⟩

/-- Un testigo exterior acota la cortadura sin afectar su ausencia de máximo. -/
example (em : ∀ p : Prop, p ∨ ¬p) {α : ZFSet.{u}} (h : IsDedekindCut α) :
    (∃ b ∈ rationalsTA, ∀ a ∈ α, RatLT a b) ∧
      (∀ a ∈ α, ∃ c ∈ α, RatLT a c) := by
  obtain ⟨b, hb, hbOut⟩ := cut_exterior_inhabited em h
  exact ⟨⟨b, hb, fun _ ha => cut_member_lt_nonmember h hb hbOut ha⟩,
    fun a ha => h.2.2.2.2 a ha⟩

/-- Un testigo de diferencia ya permite comparar dos cortaduras. -/
example {α β a : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) (hβ : β ∈ dedekindCutsTA)
    (ha : a ∈ α) (haOut : a ∉ β) : DedLT β α := by
  have hsub := cut_reverse_subset_of_witness
    (TA_PRO_00079_mem_dedekindCuts_iff.mp hα) (TA_PRO_00079_mem_dedekindCuts_iff.mp hβ) ha haOut
  exact ⟨⟨hβ, hα, hsub⟩, fun h => haOut (h.symm ▸ ha)⟩

/-- La inclusión puede ser incomparable en subconjuntos racionales arbitrarios. -/
example : ∃ A B : ZFSet.{u}, A ⊆ rationalsTA ∧ B ⊆ rationalsTA ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A := by
  refine ⟨{ratZero}, {ratOne}, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [ZFSet.mem_singleton.mp ha]
    exact ratZero_mem_rationalsTA
  · intro a ha
    rw [ZFSet.mem_singleton.mp ha]
    exact ratOne_mem_rationalsTA
  · intro h
    exact TA_PRO_00059_ratZero_ne_one (ZFSet.mem_singleton.mp (h (ZFSet.mem_singleton.mpr rfl)))
  · intro h
    exact TA_PRO_00059_ratZero_ne_one (ZFSet.mem_singleton.mp (h (ZFSet.mem_singleton.mpr rfl))).symm

private def negTwo : FractionCodes := ⟨(0, 2), (1, 0), by decide⟩
private def zero : FractionCodes := ⟨(0, 0), (1, 0), by decide⟩
private def sevenFifths : FractionCodes := ⟨(7, 0), (5, 0), by decide⟩
private def sevenFifths' : FractionCodes := ⟨(0, 14), (0, 10), by decide⟩
private def tenSevenths : FractionCodes := ⟨(10, 0), (7, 0), by decide⟩

/- −2 pertenece aunque su cuadrado excede 2. Cero y 7/5 pertenecen, y 10/7 queda fuera. -/
example : alphaTwoMemCodes negTwo = true := rfl
example : alphaTwoMemCodes zero = true := rfl
example : alphaTwoMemCodes sevenFifths = true := rfl
example : alphaTwoMemCodes tenSevenths = false := rfl

example : ratClassOfCodes.{u} negTwo ∈ alphaTwoCut :=
  (alphaTwoMemCodes_spec negTwo).mp rfl
example : ratClassOfCodes.{u} zero ∈ alphaTwoCut :=
  (alphaTwoMemCodes_spec zero).mp rfl
example : ratClassOfCodes.{u} sevenFifths ∈ alphaTwoCut :=
  (alphaTwoMemCodes_spec sevenFifths).mp rfl
example : ratClassOfCodes.{u} tenSevenths ∉ alphaTwoCut := by
  intro h
  have htrue : alphaTwoMemCodes tenSevenths = true := (alphaTwoMemCodes_spec tenSevenths).mpr h
  cases htrue

private theorem intCodeClass_eq {m n : Nat × Nat} (h : m.1 + n.2 = m.2 + n.1) :
    intClassOfCodes.{u} m = intClassOfCodes.{u} n :=
  (TA_PRO_00038_natEncode_class_eq_iff m.1 m.2 n.1 n.2).mpr h

/-- Cambiar el signo y la escala de ambos enteros no altera el test de α₂. -/
example : alphaTwoMemCodes sevenFifths = alphaTwoMemCodes sevenFifths' :=
  alphaTwoMemCodes_congr.{u}
    ((ratClassOfCodes_eq_iff_products sevenFifths sevenFifths').mpr (intCodeClass_eq rfl))

/-- La comparación racional también decide secciones a partir de dos nombres. -/
example : ratClassOfCodes.{u} sevenFifths ∈ rationalSection (ratClassOfCodes.{u} tenSevenths) :=
  (compareRatCodes_lt_iff_mem_section sevenFifths tenSevenths).mp rfl

example {q : ZFSet.{u}} (hq : q ∈ rationalsTA) : q ≠ rationalSection q :=
  rational_ne_rationalSection hq

/-- Las dos equivalencias de orden usan valores del triple que es inyectivo. -/
example {p q α β : ZFSet.{u}}
    (hp : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction p α)
    (hq : FunctionValue rationalsTA dedekindCutsTA dedekindEmbeddingFunction q β) :
    InjectiveTriple (rationalsTA : ZFSet.{u}) dedekindCutsTA dedekindEmbeddingFunction ∧
      (RatLE p q ↔ DedLE α β) ∧ (RatLT p q ↔ DedLT α β) :=
  ⟨dedekindEmbedding_injective, dedekindEmbedding_le_iff hp hq, dedekindEmbedding_lt_iff hp hq⟩

/-- La imagen usa la operación conjuntista sobre el dominio entero del mismo triple. -/
example : (alphaTwoCut : ZFSet.{u}) ∈ dedekindCutsTA ∧ (alphaTwoCut : ZFSet.{u}) ∉
    functionImage rationalsTA dedekindCutsTA dedekindEmbeddingFunction rationalsTA :=
  alphaTwo_outside_dedekindEmbedding_image

#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.mem_alphaTwoCut_iff_square
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.squareFractionCodes
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.squareFractionCodes_value
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.alphaTwoMemCodes
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.alphaTwoMemCodes_spec
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.alphaTwoMemCodes_congr
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.alphaTwoMemCodes_respects_ratRel
#print axioms TratadoAnalisis.Dedekind.Chapter05AlphaTwo.alphaTwoCut_rationalSection_distinguishing_member

#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_value_iff
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_injective
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_le_iff
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_lt_iff
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbeddingImage
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.mem_dedekindEmbedding_image_iff
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.alphaTwo_outside_dedekindEmbedding_image
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_not_surjective
#print axioms TratadoAnalisis.Dedekind.Chapter05Embedding.dedekindEmbedding_image_proper_subset

#print axioms TratadoAnalisis.Dedekind.Chapter05RationalSection.compareRatCodes_lt_iff_mem_section
#print axioms TratadoAnalisis.Dedekind.Chapter05RationalSection.rational_ne_rationalSection
