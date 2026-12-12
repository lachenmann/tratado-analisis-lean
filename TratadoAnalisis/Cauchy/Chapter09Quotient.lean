import TratadoAnalisis.Cauchy.Quotient
import TratadoAnalisis.Foundations.UnaryQuotient

namespace TratadoAnalisis.Cauchy.Chapter09Quotient

universe u

open CauchySequences CauchyQuotient
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.UnaryQuotient (SurjectiveTriple)
open Naturals.Recursion

def classFunction {domain : ZFSet.{u}}
    (operation : {input : ZFSet.{u} // input ∈ domain} → CauchyQuotient.{u}) : ZFSet.{u} :=
  functionOfRelation domain cauchyQuotientTA
    (fun input result => ∃ membership : input ∈ domain,
      result = (operation ⟨input, membership⟩).val)

theorem classFunction_isFunction {domain : ZFSet.{u}}
    (operation : {input : ZFSet.{u} // input ∈ domain} → CauchyQuotient.{u}) :
    IsFunctionTriple domain cauchyQuotientTA (classFunction operation) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro input membership
  refine ⟨_, ⟨(operation ⟨input, membership⟩).property, membership, rfl⟩, ?_⟩
  rintro result ⟨_, _, equal⟩
  exact equal

theorem classFunction_value_iff {domain : ZFSet.{u}}
    (operation : {input : ZFSet.{u} // input ∈ domain} → CauchyQuotient.{u})
    (input : {value : ZFSet.{u} // value ∈ domain}) {result : ZFSet.{u}} :
    FunctionValue domain cauchyQuotientTA (classFunction operation) input.val result ↔
      result = (operation input).val := by
  unfold classFunction
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, _, equal⟩
    exact equal
  · rintro rfl
    exact ⟨input.property, (operation input).property, input.property, rfl⟩

def cauchyProjection : ZFSet.{u} :=
  classFunction (domain := cauchySequences) ofSequence

theorem cauchyProjection_value_iff (sequence : RationalCauchySequence.{u}) {result : ZFSet.{u}} :
    FunctionValue cauchySequences cauchyQuotientTA cauchyProjection sequence.val result ↔
      result = cauchyClass sequence :=
  classFunction_value_iff (domain := cauchySequences) ofSequence sequence

theorem cauchyProjection_surjective :
    SurjectiveTriple cauchySequences cauchyQuotientTA cauchyProjection.{u} := by
  refine ⟨classFunction_isFunction (domain := cauchySequences) ofSequence, ?_⟩
  intro result membership
  obtain ⟨sequence, equal⟩ := mem_cauchyQuotientTA_iff.mp membership
  exact ⟨sequence.val, sequence.property, (cauchyProjection_value_iff sequence).mpr equal⟩

abbrev classPairs : ZFSet.{u} :=
  cartesianProductFoundational cauchyQuotientTA cauchyQuotientTA

def binaryClassFunction (operation : CauchyQuotient.{u} → CauchyQuotient.{u} →
    CauchyQuotient.{u}) : ZFSet.{u} :=
  functionOfRelation classPairs cauchyQuotientTA fun input result =>
    ∃ left right : CauchyQuotient.{u},
      input = ZFSet.pair left.val right.val ∧ result = (operation left right).val

theorem binaryClassFunction_isFunction (operation : CauchyQuotient.{u} → CauchyQuotient.{u} →
    CauchyQuotient.{u}) :
    IsFunctionTriple classPairs cauchyQuotientTA (binaryClassFunction operation) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro input membership
  obtain ⟨left, leftMem, right, rightMem, rfl⟩ := (ZFSet.mem_sep.mp membership).2
  refine ⟨_, ⟨(operation ⟨left, leftMem⟩ ⟨right, rightMem⟩).property,
    ⟨left, leftMem⟩, ⟨right, rightMem⟩, rfl, rfl⟩, ?_⟩
  rintro result ⟨_, first, second, pairEq, equal⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective pairEq
  exact equal

theorem binaryClassFunction_value_iff (operation : CauchyQuotient.{u} → CauchyQuotient.{u} →
    CauchyQuotient.{u}) (left right : CauchyQuotient.{u}) {result : ZFSet.{u}} :
    FunctionValue classPairs cauchyQuotientTA (binaryClassFunction operation)
      (ZFSet.pair left.val right.val) result ↔ result = (operation left right).val := by
  unfold binaryClassFunction
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, first, second, pairEq, equal⟩
    obtain ⟨leftEq, rightEq⟩ := ZFSet.pair_injective pairEq
    rw [(Subtype.ext leftEq : left = first), (Subtype.ext rightEq : right = second)]
    exact equal
  · rintro rfl
    exact ⟨mem_cartesianProductFoundational.mpr ⟨left.property, right.property⟩,
      (operation left right).property, left, right, rfl, rfl⟩

theorem binaryClassFunction_existsUnique
    (operation : CauchyQuotient.{u} → CauchyQuotient.{u} → CauchyQuotient.{u})
    (pointwise : RationalCauchySequence.{u} → RationalCauchySequence.{u} →
      RationalCauchySequence.{u})
    (descends : ∀ first second, operation (ofSequence first) (ofSequence second) =
      ofSequence (pointwise first second)) :
    ∃! candidate : ZFSet.{u}, IsFunctionTriple classPairs cauchyQuotientTA candidate ∧
      ∀ first second : RationalCauchySequence.{u},
        FunctionValue classPairs cauchyQuotientTA candidate
          (ZFSet.pair (cauchyClass first) (cauchyClass second))
          (cauchyClass (pointwise first second)) := by
  have functional := binaryClassFunction_isFunction operation
  refine ⟨binaryClassFunction operation, ⟨functional, ?_⟩, ?_⟩
  · intro first second
    apply (binaryClassFunction_value_iff operation (ofSequence first) (ofSequence second)).mpr
    exact congrArg Subtype.val (descends first second).symm
  · rintro candidate ⟨candidateFunc, evaluates⟩
    have candidateMem := TA_PRO_00014_mem_functionSpace_iff.mpr candidateFunc
    apply (function_eq_iff_values candidateMem (TA_PRO_00014_mem_functionSpace_iff.mpr functional)).mpr
    intro input membership result actual resultValue actualValue
    obtain ⟨left, leftMem, right, rightMem, rfl⟩ := (ZFSet.mem_sep.mp membership).2
    obtain ⟨first, rfl⟩ := mem_cauchyQuotientTA_iff.mp leftMem
    obtain ⟨second, rfl⟩ := mem_cauchyQuotientTA_iff.mp rightMem
    have actualEq := (binaryClassFunction_value_iff operation (ofSequence first)
      (ofSequence second)).mp actualValue
    rw [descends] at actualEq
    exact (functionValue_unique candidateMem membership resultValue
      (evaluates first second)).trans actualEq.symm

def cauchyAddFunction : ZFSet.{u} := binaryClassFunction CauchyQuotient.add

theorem cauchyAddFunction_isFunction :
    IsFunctionTriple classPairs cauchyQuotientTA cauchyAddFunction.{u} :=
  binaryClassFunction_isFunction CauchyQuotient.add

theorem cauchyAddFunction_value_iff (left right : CauchyQuotient.{u}) {result : ZFSet.{u}} :
    FunctionValue classPairs cauchyQuotientTA cauchyAddFunction (ZFSet.pair left.val right.val)
      result ↔ result = (left.add right).val :=
  binaryClassFunction_value_iff CauchyQuotient.add left right

theorem cauchyAddFunction_existsUnique :
    ∃! candidate : ZFSet.{u}, IsFunctionTriple classPairs cauchyQuotientTA candidate ∧
      ∀ first second : RationalCauchySequence.{u},
        FunctionValue classPairs cauchyQuotientTA candidate
          (ZFSet.pair (cauchyClass first) (cauchyClass second)) (cauchyClass (first.add second)) :=
  binaryClassFunction_existsUnique CauchyQuotient.add RationalCauchySequence.add add_ofSequence

def cauchyMulFunction : ZFSet.{u} := binaryClassFunction CauchyQuotient.mul

theorem cauchyMulFunction_isFunction :
    IsFunctionTriple classPairs cauchyQuotientTA cauchyMulFunction.{u} :=
  binaryClassFunction_isFunction CauchyQuotient.mul

theorem cauchyMulFunction_value_iff (left right : CauchyQuotient.{u}) {result : ZFSet.{u}} :
    FunctionValue classPairs cauchyQuotientTA cauchyMulFunction (ZFSet.pair left.val right.val)
      result ↔ result = (left.mul right).val :=
  binaryClassFunction_value_iff CauchyQuotient.mul left right

theorem cauchyMulFunction_existsUnique :
    ∃! candidate : ZFSet.{u}, IsFunctionTriple classPairs cauchyQuotientTA candidate ∧
      ∀ first second : RationalCauchySequence.{u},
        FunctionValue classPairs cauchyQuotientTA candidate
          (ZFSet.pair (cauchyClass first) (cauchyClass second)) (cauchyClass (first.mul second)) :=
  binaryClassFunction_existsUnique CauchyQuotient.mul RationalCauchySequence.mul mul_ofSequence

def cauchyNegFunction : ZFSet.{u} :=
  classFunction (domain := cauchyQuotientTA) CauchyQuotient.neg

theorem cauchyNegFunction_isFunction :
    IsFunctionTriple cauchyQuotientTA cauchyQuotientTA cauchyNegFunction.{u} :=
  classFunction_isFunction (domain := cauchyQuotientTA) CauchyQuotient.neg

theorem cauchyNegFunction_value_iff (input : CauchyQuotient.{u}) {result : ZFSet.{u}} :
    FunctionValue cauchyQuotientTA cauchyQuotientTA cauchyNegFunction input.val result ↔
      result = input.neg.val :=
  classFunction_value_iff (domain := cauchyQuotientTA) CauchyQuotient.neg input

theorem cauchyNegFunction_existsUnique :
    ∃! candidate : ZFSet.{u}, IsFunctionTriple cauchyQuotientTA cauchyQuotientTA candidate ∧
      ∀ sequence : RationalCauchySequence.{u},
        FunctionValue cauchyQuotientTA cauchyQuotientTA candidate (cauchyClass sequence)
          (cauchyClass sequence.neg) := by
  refine ⟨cauchyNegFunction, ⟨cauchyNegFunction_isFunction, ?_⟩, ?_⟩
  · intro sequence
    apply (cauchyNegFunction_value_iff (ofSequence sequence)).mpr
    exact congrArg Subtype.val (neg_ofSequence sequence).symm
  · rintro candidate ⟨functional, evaluates⟩
    have candidateMem := TA_PRO_00014_mem_functionSpace_iff.mpr functional
    apply (function_eq_iff_values candidateMem
      (TA_PRO_00014_mem_functionSpace_iff.mpr cauchyNegFunction_isFunction)).mpr
    intro input membership result actual resultValue actualValue
    obtain ⟨sequence, rfl⟩ := mem_cauchyQuotientTA_iff.mp membership
    have actualEq := (cauchyNegFunction_value_iff (ofSequence sequence)).mp actualValue
    rw [neg_ofSequence] at actualEq
    exact (functionValue_unique candidateMem membership resultValue
      (evaluates sequence)).trans actualEq.symm

def cauchySubFunction : ZFSet.{u} := binaryClassFunction CauchyQuotient.sub

theorem cauchySubFunction_isFunction :
    IsFunctionTriple classPairs cauchyQuotientTA cauchySubFunction.{u} :=
  binaryClassFunction_isFunction CauchyQuotient.sub

theorem cauchySubFunction_value_iff (left right : CauchyQuotient.{u}) {result : ZFSet.{u}} :
    FunctionValue classPairs cauchyQuotientTA cauchySubFunction (ZFSet.pair left.val right.val)
      result ↔ result = (left.sub right).val :=
  binaryClassFunction_value_iff CauchyQuotient.sub left right

theorem cauchySubFunction_existsUnique :
    ∃! candidate : ZFSet.{u}, IsFunctionTriple classPairs cauchyQuotientTA candidate ∧
      ∀ first second : RationalCauchySequence.{u},
        FunctionValue classPairs cauchyQuotientTA candidate
          (ZFSet.pair (cauchyClass first) (cauchyClass second)) (cauchyClass (first.sub second)) :=
  binaryClassFunction_existsUnique CauchyQuotient.sub RationalCauchySequence.sub sub_ofSequence

end TratadoAnalisis.Cauchy.Chapter09Quotient
