import TratadoAnalisis.Cauchy.Inverse
import TratadoAnalisis.Foundations.UniqueRuleFunction

namespace TratadoAnalisis.Cauchy.Chapter09Inverse

universe u

open CauchyQuotient CauchySequences RationalConvergence RationalSequences
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Multiplicative

theorem safeReciprocal_of_not_converges (em : ∀ prop : Prop, prop ∨ ¬prop)
    (input : RationalCauchySequence.{u}) (hne : ¬ RationalConverges input.val ratZero) :
    ∃ hsafe : safeReciprocal input.val ∈ cauchySequences,
      CauchyEquivalent (input.mul ⟨safeReciprocal input.val, hsafe⟩)
        (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA) := by
  have hsep := eventuallySeparatedFromZero_of_not_converges em
    (TA_DEF_00111_mem_cauchySequences_iff.mp input.property) hne
  have hsafe := safeReciprocal_mem_cauchySequences input.property hsep
  exact ⟨hsafe, mul_safeReciprocal_equivalent_one input hsep hsafe⟩

def InverseRelation (input output : ZFSet.{u}) : Prop :=
  ∃ left right : Nonzero.{u}, input = left.val ∧ output = right.val ∧
    left.toClass.mul right.toClass = one

theorem inverseRelation_iff (left right : Nonzero.{u}) :
    InverseRelation left.val right.val ↔ left.toClass.mul right.toClass = one := by
  constructor
  · rintro ⟨input, output, hleft, hright, hmul⟩
    rwa [Subtype.ext hleft, Subtype.ext hright]
  · exact fun hmul => ⟨left, right, rfl, rfl, hmul⟩

theorem inverseRelation_exists_unique (em : ∀ prop : Prop, prop ∨ ¬prop)
    (input : ZFSet.{u}) (hin : input ∈ nonzeroTA) :
    ∃! output : ZFSet.{u}, output ∈ nonzeroTA ∧ InverseRelation input output := by
  let left : Nonzero.{u} := ⟨input, hin⟩
  have hmul := (inverse_law em left).1
  refine ⟨(inv em left).val, ⟨(inv em left).property,
    (inverseRelation_iff left (inv em left)).mpr hmul⟩, ?_⟩
  rintro output ⟨hout, hrel⟩
  have heq := inverse_unique ((inverseRelation_iff left ⟨output, hout⟩).mp hrel) hmul
  exact congrArg Subtype.val heq

def inverseFunction : ZFSet.{u} :=
  functionOfRelation nonzeroTA nonzeroTA InverseRelation

theorem inverseFunction_isFunction (em : ∀ prop : Prop, prop ∨ ¬prop) :
    IsFunctionTriple nonzeroTA nonzeroTA inverseFunction.{u} :=
  TA_PRO_00014_mem_functionSpace_iff.mp
    (functionOfRelation_mem (inverseRelation_exists_unique em))

theorem inverseFunction_exists_unique (em : ∀ prop : Prop, prop ∨ ¬prop) :
    ∃! func : ZFSet.{u}, IsFunctionTriple nonzeroTA nonzeroTA func ∧
      ∀ input : ZFSet.{u}, input ∈ nonzeroTA → ∀ output : ZFSet.{u},
        FunctionValue nonzeroTA nonzeroTA func input output → InverseRelation input output :=
  (TA_PRO_00427_unique_rule_function nonzeroTA nonzeroTA InverseRelation
    (inverseRelation_exists_unique em)).1

theorem inverseFunction_value_iff (left right : Nonzero.{u}) :
    FunctionValue nonzeroTA nonzeroTA inverseFunction left.val right.val ↔
      left.toClass.mul right.toClass = one := by
  unfold inverseFunction
  rw [functionOfRelation_value_iff, inverseRelation_iff left right]
  exact ⟨fun hval => hval.2.2, fun hmul => ⟨left.property, right.property, hmul⟩⟩

theorem inverseFunction_value (em : ∀ prop : Prop, prop ∨ ¬prop) (input : Nonzero.{u}) :
    FunctionValue nonzeroTA nonzeroTA inverseFunction input.val (inv em input).val :=
  (inverseFunction_value_iff input (inv em input)).mpr (inverse_law em input).1

end TratadoAnalisis.Cauchy.Chapter09Inverse
