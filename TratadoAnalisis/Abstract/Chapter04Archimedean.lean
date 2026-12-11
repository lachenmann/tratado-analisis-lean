import TratadoAnalisis.Abstract.NumeralArithmetic
import TratadoAnalisis.Abstract.PrimeDensityClosure0009
import TratadoAnalisis.Rationals.Chapter03Embedding

/-! Puentes de §§4.4–4.5 sobre el grafo canónico de numerales. -/

namespace TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean

universe u

open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.AbstractCompleteness.NumeralArithmetic
open TratadoAnalisis.AbstractCompleteness.Density0009
open TratadoAnalisis.Dedekind.FieldPredicates
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Chapter03Embedding
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.NatEmbedding
open TratadoAnalisis.Rationals.OrderDefinition

/-- §4.4.1. La caracterización por falta de cota usa tercero excluido
al extraer un numeral que quede por encima de un elemento dado. -/
theorem archimedean_iff_numeral_image_unbounded
    (em : ∀ p : Prop, p ∨ ¬p)
    {F zero one : ZFSet.{u}}
    {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {le : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    IsArchimedeanGraphEditorialManual F zero one add le ↔
      ¬ ∃ b, IsUpperBound F
        (NumeralGraphImageManual F (CanonicalNumeralGraphManual F zero one add)) le b := by
  let G := CanonicalNumeralGraphManual F zero one add
  let N := NumeralGraphImageManual F G
  constructor
  · rintro hArch ⟨b, hb⟩
    obtain ⟨n, hn, y, hy, hby⟩ := hArch b hb.1
    have hyF := numeral_mem h hy
    have hyN : y ∈ N := (mem_numeralGraphImage_iff_manual F G y).mpr ⟨hyF, n, hn, hy⟩
    exact ((strictFromLe_iff_no_reverse_manual F le h.2.1 b y hb.1 hyF).mp hby).2
      (hb.2 y hyN)
  · intro hUnbounded x hx
    have hxNotUpper : ¬ IsUpperBound F N le x := fun hBound => hUnbounded ⟨x, hBound⟩
    obtain ⟨y, hyN, hnot⟩ := not_upper_has_non_le_member_manual em F N le x hx hxNotUpper
    obtain ⟨hyF, n, hn, hy⟩ := (mem_numeralGraphImage_iff_manual F G y).mp hyN
    have hxy := (h.2.1.2.2.2 x y hx hyF).resolve_right hnot
    exact ⟨n, hn, y, hy,
      (strictFromLe_iff_no_reverse_manual F le h.2.1 x y hx hyF).mpr ⟨hxy, hnot⟩⟩

/-- Para cada épsilon positivo existe un natural no nulo cuyo numeral
tiene un recíproco estrictamente entre cero y épsilon. -/
def HasSmallNumeralReciprocals (F zero one : ZFSet.{u})
    (add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (le : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ ε ∈ F, StrictFromLeManual le zero ε →
    ∃ n ∈ omegaTA, n ≠ ∅ ∧ ∃ v r : ZFSet.{u},
      NumeralValue F zero one add n v ∧ r ∈ F ∧
      mul v r one ∧ mul r v one ∧
      StrictFromLeManual le zero r ∧ StrictFromLeManual le r ε

/-- §4.4.2. La caracterización usa la totalidad positiva del orden
y la inversión estricta entre positivos. -/
theorem archimedean_iff_small_numeral_reciprocals
    {F zero one : ZFSet.{u}}
    {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {le : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : IsOrderedFieldFoundational F zero one add mul le) :
    IsArchimedeanGraphEditorialManual F zero one add le ↔
      HasSmallNumeralReciprocals F zero one add mul le := by
  constructor
  · intro hArch ε hε hεPos
    obtain ⟨n, v, r, hn, hv, _, hrP, hvPos, hrPos, hrLt, hvr, hrv⟩ :=
      prime_numeral_inverse_below_positive_manual F zero one add mul le h hArch ε hε hεPos
    have hr := (primeSubfieldCore_isSubfield_manual F zero one add mul h.1).2.1 hrP
    refine ⟨n, hn, ?_, v, r, hv, hr, hvr, hrv, hrPos, hrLt⟩
    rintro rfl
    exact hvPos.2 (numeral_zero h hv).symm
  · intro hRecip x hx
    have hone : one ∈ F := h.1.2.2.1
    have hzero : zero ∈ F := h.1.1.2.1
    have horder := h.2.1
    rcases horder.2.2.2 x one hx hone with hxOne | honeX
    · have h1 : succ (∅ : ZFSet.{u}) ∈ omegaTA :=
        omegaTA_isInductive.2 _ omegaTA_isInductive.1
      have h2 : succ (succ (∅ : ZFSet.{u})) ∈ omegaTA := omegaTA_isInductive.2 _ h1
      obtain ⟨v, hv, hvG⟩ := numeral_exists h h2
      have honeV := numeral_step_strict h h1 (numeral_one h) hvG
      exact ⟨_, h2, v, hvG, le_strict_trans h hx hone hv hxOne honeV⟩
    · have hxPos := rel_strict_le_trans_grid_manual F le horder zero one x hzero hone hx
        (ordered_zero_lt_one_manual F zero one add mul le h) honeX
      obtain ⟨ix, hix, hxxi, hixx⟩ := h.1.2.2.2.2.2.2.2.2 x hx hxPos.2.symm
      have hixPos := rel_inverse_positive_manual F zero one add mul le h x ix hx hix hxPos hxxi
      obtain ⟨n, hn, _, v, r, hvG, hr, hvr, hrv, hrPos, hrIx⟩ := hRecip ix hix hixPos
      exact ⟨n, hn, v, hvG,
        rel_inverse_strict_antitone_manual F zero one add mul le h
          r ix v x hr hix (numeral_mem h hvG) hx hrPos hixPos hrIx hrv hvr hixx hxxi⟩

/-- §4.4.3. La recursión abstracta y la incrustación de §3.8.1
tienen el mismo grafo. -/
theorem rational_canonical_numeral_graph :
    CanonicalNumeralGraphManual (rationalsTA : ZFSet.{u}) ratZero ratOne RatAdd =
      natEmbeddingGraph := by
  symm
  apply canonicalNumeralGraph_unique_manual rationalsTA ratZero ratOne RatAdd
    ratZero_mem_rationalsTA ratOne_mem_rationalsTA
  · intro x hx y hy
    obtain ⟨z, hz, hxy⟩ := ratAdd_exists hx hy
    exact ⟨z, ⟨hz, hxy⟩, fun w hw => RatAdd_unique hx hy hw.2 hxy⟩
  · refine ⟨TA_DEF_00063_natEmbeddingGraph_isFunc, natRatEmbed_value_iff_graph.mp natRatEmbed_zero, ?_⟩
    intro n x y hn hnx _ _ hAdd
    obtain rfl := (natRational_value_iff hn).mp hnx
    have he := RatAdd_unique (natRational_mem hn) ratOne_mem_rationalsTA
      hAdd (TA_COR_00008_natRational_succ hn)
    subst y
    exact natRational_graph (omegaTA_isInductive.2 _ hn)

/-- La igualdad de grafos da la igualdad de los triples funcionales. -/
theorem rational_canonical_numeral_triple :
    functionTriple omegaTA (rationalsTA : ZFSet.{u})
      (CanonicalNumeralGraphManual rationalsTA ratZero ratOne RatAdd) = natEmbeddingFunction := by
  rw [rational_canonical_numeral_graph]
  rfl

/-- La propiedad abstracta y la del capítulo 3 cuantifican sobre los
mismos valores del mismo triple, con el orden racional canónico. -/
theorem rational_archimedean_iff_chapter03 :
    IsArchimedeanGraphEditorialManual (rationalsTA : ZFSet.{u}) ratZero ratOne RatAdd RatLE ↔
      RationalArchimedean.{u} := by
  constructor
  · rintro h x hx
    obtain ⟨n, hn, y, hy, hxy⟩ := h x hx
    rw [rational_canonical_numeral_graph] at hy
    exact ⟨n, hn, y, natRatEmbed_value_iff_graph.mpr hy, hxy⟩
  · rintro h x hx
    obtain ⟨n, hn, y, hy, hxy⟩ := h x hx
    rw [natRatEmbed_value_iff_graph, ← rational_canonical_numeral_graph] at hy
    exact ⟨n, hn, y, hy, hxy⟩

theorem rational_archimedean_editorial :
    IsArchimedeanGraphEditorialManual (rationalsTA : ZFSet.{u}) ratZero ratOne RatAdd RatLE :=
  rational_archimedean_iff_chapter03.mpr rational_archimedean

/-- §4.5.2. El punto intermedio del primo pertenece al subcuerpo dado.
El tercero excluido se recibe para la densidad del primo. -/
theorem archimedean_subfield_dense
    (em : ∀ p : Prop, p ∨ ¬p)
    {F K zero one : ZFSet.{u}}
    {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {le : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : IsOrderedFieldFoundational F zero one add mul le)
    (hArch : IsArchimedeanGraphEditorialManual F zero one add le)
    (hK : IsSubfieldRelationalManual F K zero one add mul) :
    IsOrderDenseSubsetManual F K le :=
  orderDense_mono_manual F (PrimeSubfieldCoreManual F zero one add mul) K le
    (primeSubfieldCore_subset_subfield_manual F K zero one add mul hK)
    hK.2.1 (TA_THM_00036_prime_dense_archimedean_manual em F zero one add mul le h hArch)

end TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean
