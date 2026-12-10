import TratadoAnalisis.Integers.Chapter02Arithmetic
import TratadoAnalisis.Integers.Chapter02Representatives
import TratadoAnalisis.Rationals.IntegerPrep

/-! Auditoría del capítulo 2, con controles de representación y de compatibilidad. -/

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Integers.Domain
open TratadoAnalisis.Integers.Chapter02Arithmetic
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.FunctionSpace

example : (integersTA : ZFSet.{u}) = quotientSet intDomain intRel := rfl

example (x y z : ZFSet.{u}) :
    IntSub x y z ↔ TratadoAnalisis.Rationals.IntegerPrep.IntSubValue x y z := Iff.rfl

example {x z : ZFSet.{u}} (hx : x ∈ integersTA) (hz : z ∈ integersTA) :
    ∃! y : ZFSet.{u}, y ∈ integersTA ∧ IntAdd x y z :=
  intAdd_equation_exists_unique hx hz

/- La solución de 1 + y = 0 es el valor de la sustracción 0 - 1. -/
example :
    ZFSet.pair (ZFSet.pair (intZero : ZFSet.{u}) intOne) (intNegativeForm 1) ∈
      intSubGraph := by
  have hn : IntNeg (intOne : ZFSet.{u}) (intNegativeForm 1) := intNeg_positive_negative 1
  have hm : (intNegativeForm 1 : ZFSet.{u}) ∈ integersTA := intNegativeForm_mem_integersTA 1
  obtain ⟨z, hz, _⟩ := intAddGraph_isFunc.2 (ZFSet.pair (intOne : ZFSet.{u}) (intNegativeForm 1))
    (mem_cartesianProductFoundational.mpr ⟨intOne_mem_integersTA, hm⟩)
  have he : z = intZero := intAdd_neg_right intOne_mem_integersTA hn hz.2
  exact (intAdd_equation_solution intOne_mem_integersTA hm intZero_mem_integersTA).mp
    (he ▸ hz.2)

/- Prueba puntual de la preservación de 1 + 1 usando ambos grafos. -/
example : IntAdd (intOne : ZFSet.{u}) intOne (intPositiveForm 2) := by
  refine intEmbedTriple_add (c := natEncode 2) intEmbedTriple_one intEmbedTriple_one ?_ ?_
  · exact intEmbedTriple_value_iff_graph.mpr (intEmbedGraph_natEncode 2)
  · exact natAddGraph_natEncode 1 1

#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intNeg_class_swap
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intNegTriple_exists_unique
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.IntSub
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intSubGraph
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.mem_intSubGraph_iff
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intSubGraph_isFunc
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intSub_iff_add
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intAdd_equation_solution
#print axioms TratadoAnalisis.Integers.Chapter02Arithmetic.intAdd_equation_exists_unique
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_isFunction
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_value_iff_graph
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_value_iff
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_injective
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_zero
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_one
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_add
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_mul
#print axioms TratadoAnalisis.Integers.Chapter02Embedding.intEmbedTriple_le_iff
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.intRel_pair_iff
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.intClass_eq_iff_cross_add
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.IntPositiveWitness
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.IntNegativeWitness
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.int_sign_normal_form_graph
#print axioms TratadoAnalisis.Integers.Chapter02Representatives.intLE_class_iff_cross_add
