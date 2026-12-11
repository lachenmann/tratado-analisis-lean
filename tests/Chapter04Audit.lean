import TratadoAnalisis.Abstract.Chapter04Archimedean
import TratadoAnalisis.Abstract.Chapter04Completion
import TratadoAnalisis.Abstract.Chapter04Intervals
import TratadoAnalisis.Abstract.CompletenessFourWays

/-! Cotejo de las interfaces conjuntistas y auditoría axiomática del capítulo 4. -/

universe u

open TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean
open TratadoAnalisis.AbstractCompleteness.Chapter04Completion
open TratadoAnalisis.AbstractCompleteness.Chapter04Field
open TratadoAnalisis.AbstractCompleteness.Chapter04Intervals
open TratadoAnalisis.AbstractCompleteness.Equivalences
open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Chapter03Embedding
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Multiplicative

section ArbitraryField

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

/-- Un cuerpo cualquiera basta para la ley disyuntiva, con tercero excluido explícito. -/
example (em : ∀ p : Prop, p ∨ ¬p) (h : IsFieldFoundational F zero one add mul)
    {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) (hm : mul a b zero) :
    a = zero ∨ b = zero :=
  field_mul_eq_zero_or em h ha hb hm

/-- Coincidir en los extremos conserva el punto del intervalo cerrado y excluye
    el mismo punto de los dos intervalos semiabiertos. -/
example (h : IsTotalOrderFoundational F le) {a : ZFSet.{u}} (ha : a ∈ F) :
    a ∈ closedInterval F le a a ∧
      a ∉ leftClosedInterval F le a a ∧ a ∉ rightClosedInterval F le a a :=
  ⟨mem_closedInterval_iff.mpr ⟨ha, h.1 a ha, h.1 a ha⟩,
    fun hm => (mem_leftClosedInterval_iff.mp hm).2.2.2 rfl,
    fun hm => (mem_rightClosedInterval_iff.mp hm).2.1.2 rfl⟩

/-- El intervalo abierto recibe un testigo con los extremos estrictos, sin arquimedianidad. -/
example (h : IsOrderedFieldFoundational F zero one add mul le)
    {a b : ZFSet.{u}} (ha : a ∈ F) (hb : b ∈ F) (hab : StrictFromLeManual le a b) :
    ∃ x : ZFSet.{u}, x ∈ openInterval F le a b :=
  (openInterval_inhabited_iff h ha hb).mp hab

/-- La condición cruzada relaciona índices independientes y la conclusión
    positiva pertenece al intervalo de cada índice. -/
example (h : HasClosedIntervalIntersectionPositive F le)
    {I G H i j a b : ZFSet.{u}} (hi : i ∈ I) (hj : j ∈ I)
    (hg : IsFuncFoundational I F G) (hh : IsFuncFoundational I F H)
    (hcross : CrossOrdered I G H le) (ha : ZFSet.pair i a ∈ G) (hb : ZFSet.pair j b ∈ H) :
    le a b ∧ ∃ c ∈ F, ∀ k l r : ZFSet.{u}, k ∈ I →
      ZFSet.pair k l ∈ G → ZFSet.pair k r ∈ H → c ∈ closedInterval F le l r := by
  obtain ⟨c, hc, hpoint⟩ := h I G H ⟨i, hi⟩ hg hh hcross
  have hmem := mem_closedIntervalIntersection_iff.mpr ⟨hc, hpoint⟩
  exact ⟨hcross i j a b hi hj ha hb, c, mem_closedIntervalIntersection_iff_intervals.mp hmem⟩

/-- Cualquier completación proporciona un racional intermedio mediante
    valores de su propio triple. -/
example (em : ∀ p : Prop, p ∨ ¬p) {f x y : ZFSet.{u}}
    (h : IsRationalOrderedCompletion F zero one add mul le f)
    (hx : x ∈ F) (hy : y ∈ F) (hxy : StrictFromLeManual le x y) :
    ∃ q ∈ rationalsTA, ∃ z ∈ F, FunctionValue rationalsTA F f q z ∧
      StrictFromLeManual le x z ∧ StrictFromLeManual le z y :=
  rationalOrderedCompletion_between em h hx hy hxy

/-- La propiedad del supremo da un único supremo con las hipótesis editoriales. -/
example (h : IsCompleteOrderedFieldFoundational F zero one add mul le)
    {A b : ZFSet.{u}} (hA : A ⊆ F) (hne : A ≠ ∅) (hb : IsUpperBound F A le b) :
    ∃! s : ZFSet.{u}, IsSupremum F A le s := by
  obtain ⟨s, hs⟩ := h.2 A hA hne ⟨b, hb⟩
  exact ⟨s, hs, fun t ht => h.1.2.1.2.1 t s ht.1.1 hs.1.1 (ht.2 s hs.1) (hs.2 t ht.1)⟩

/-- El mismo argumento de orden da unicidad para el ínfimo cuando existe. -/
example (h : IsTotalOrderFoundational F le) {A x y : ZFSet.{u}}
    (hx : IsInfimum F A le x) (hy : IsInfimum F A le y) : x = y :=
  h.2.1 x y hx.1.1 hy.1.1 (hy.2 x hx.1) (hx.2 y hy.1)

end ArbitraryField

/-- Los numerales racionales son el triple compuesto construido en el capítulo 3. -/
example :
    canonicalNumeralTriple (rationalsTA : ZFSet.{u}) ratZero ratOne RatAdd =
      composeTriple omegaTA integersTA rationalsTA ratEmbedTriple intEmbedTriple :=
  rational_canonical_numeral_triple.trans natRatEmbed_eq_compose

#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.archimedean_iff_numeral_image_unbounded
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.HasSmallNumeralReciprocals
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.archimedean_iff_small_numeral_reciprocals
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.rational_canonical_numeral_graph
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.rational_canonical_numeral_triple
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.rational_archimedean_iff_chapter03
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.rational_archimedean_editorial
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Archimedean.archimedean_subfield_dense

#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.IsOrderedFieldEmbeddingTriple
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.orderedFieldEmbeddingTriple_of_existing
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.IsRationalOrderedCompletion
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.orderedFieldEmbedding_image_isSubfield
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.rationalOrderedCompletion_image_dense
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Completion.rationalOrderedCompletion_between

#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.field_mul_zero_bilateral
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.field_mul_opposite_left
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.field_mul_opposites_eq
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.field_mul_left_cancel_nonzero
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.field_mul_eq_zero_or
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.difference_nonnegative_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.opposite_reverses_le_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.square_nonnegative
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.add_right_strict_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.mul_right_strict_iff_of_positive
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.canonicalNumeralTriple
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.canonicalNumeralTriple_value_iff_graph
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.canonicalNumeralTriple_exists_unique
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.orderedField_dense
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Field.subfield_isField

#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.closedInterval
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.openInterval
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.leftClosedInterval
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.rightClosedInterval
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_closedInterval_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_openInterval_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_leftClosedInterval_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_rightClosedInterval_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.closedInterval_inhabited_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.openInterval_inhabited_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.closedInterval_ne_empty_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.openInterval_ne_empty_iff
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_centeredInterval_iff_absolute
#print axioms TratadoAnalisis.AbstractCompleteness.Chapter04Intervals.mem_closedIntervalIntersection_iff_intervals
