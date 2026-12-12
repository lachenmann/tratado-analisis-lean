import TratadoAnalisis.Cauchy.Chapter09Inverse
import TratadoAnalisis.Cauchy.Chapter09Order
import TratadoAnalisis.Cauchy.Chapter09Quotient
import TratadoAnalisis.Cauchy.OrderedField
import TratadoAnalisis.Abstract.Chapter04Completion
import TratadoAnalisis.Dedekind.EmbeddingField

namespace TratadoAnalisis.Cauchy.Chapter09Field

universe u

open Chapter09Quotient Chapter09Order Chapter09Inverse CauchyQuotient
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionInverse
open Dedekind.FieldPredicates AbstractCompleteness.Chapter04Completion
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.Field Rationals.OrderDefinition Rationals.TotalOrder Rationals.Signs

def CauchyAdd (left right result : ZFSet.{u}) : Prop :=
  FunctionValue classPairs cauchyQuotientTA cauchyAddFunction (ZFSet.pair left right) result

def CauchyMul (left right result : ZFSet.{u}) : Prop :=
  FunctionValue classPairs cauchyQuotientTA cauchyMulFunction (ZFSet.pair left right) result

def CauchyLE (left right : ZFSet.{u}) : Prop := ZFSet.pair left right ∈ cauchyOrder

theorem binaryLaws (operation : CauchyQuotient.{u} → CauchyQuotient.{u} → CauchyQuotient.{u})
    (unit : CauchyQuotient.{u}) (graph : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (eval : ∀ left right : CauchyQuotient.{u}, ∀ {result},
      graph left.val right.val result ↔ result = (operation left right).val)
    (assoc : ∀ left mid right, operation (operation left mid) right = operation left (operation mid right))
    (comm : ∀ left right, operation left right = operation right left)
    (identity : ∀ input, operation input unit = input) :
    IsBinaryOperationFoundational cauchyQuotientTA graph ∧ RelAssociative cauchyQuotientTA graph ∧
      RelCommutative cauchyQuotientTA graph ∧ RelUnit cauchyQuotientTA unit.val graph := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro left hleft right hright
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    exact ⟨_, ⟨(operation first second).property, (eval first second).mpr rfl⟩,
      fun _ witness => (eval first second).mp witness.2⟩
  · intro left mid right lm lhs mr rhs hleft hmid hright hlm hlhs hmr hrhs
    let first : CauchyQuotient := ⟨left, hleft⟩
    let middle : CauchyQuotient := ⟨mid, hmid⟩
    let last : CauchyQuotient := ⟨right, hright⟩
    obtain rfl := (eval first middle).mp hlm
    obtain rfl := (eval middle last).mp hmr
    exact ((eval (operation first middle) last).mp hlhs).trans
      ((congrArg Subtype.val (assoc first middle last)).trans
        ((eval first (operation middle last)).mp hrhs).symm)
  · intro left right lr rl hleft hright hlr hrl
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    exact ((eval first second).mp hlr).trans ((congrArg Subtype.val (comm first second)).trans
      ((eval second first).mp hrl).symm)
  · intro input hinput
    let arg : CauchyQuotient := ⟨input, hinput⟩
    exact ⟨(eval arg unit).mpr (congrArg Subtype.val (identity arg).symm),
      (eval unit arg).mpr (congrArg Subtype.val ((comm unit arg).trans (identity arg)).symm)⟩

theorem cauchyDistributive : RelDistributive cauchyQuotientTA.{u} CauchyAdd CauchyMul := by
  constructor
  · intro left mid right mr lhs lm lr rhs hleft hmid hright hmr hlhs hlm hlr hrhs
    let first : CauchyQuotient := ⟨left, hleft⟩
    let middle : CauchyQuotient := ⟨mid, hmid⟩
    let last : CauchyQuotient := ⟨right, hright⟩
    obtain rfl := (cauchyAddFunction_value_iff middle last).mp hmr
    obtain rfl := (cauchyMulFunction_value_iff first middle).mp hlm
    obtain rfl := (cauchyMulFunction_value_iff first last).mp hlr
    exact ((cauchyMulFunction_value_iff first (middle.add last)).mp hlhs).trans
      ((congrArg Subtype.val (CauchyQuotient.mul_add first middle last)).trans
        ((cauchyAddFunction_value_iff (first.mul middle) (first.mul last)).mp hrhs).symm)
  · intro left mid right lm lhs lr mr rhs hleft hmid hright hlm hlhs hlr hmr hrhs
    let first : CauchyQuotient := ⟨left, hleft⟩
    let middle : CauchyQuotient := ⟨mid, hmid⟩
    let last : CauchyQuotient := ⟨right, hright⟩
    obtain rfl := (cauchyAddFunction_value_iff first middle).mp hlm
    obtain rfl := (cauchyMulFunction_value_iff first last).mp hlr
    obtain rfl := (cauchyMulFunction_value_iff middle last).mp hmr
    exact ((cauchyMulFunction_value_iff (first.add middle) last).mp hlhs).trans
      ((congrArg Subtype.val (CauchyQuotient.add_mul first middle last)).trans
        ((cauchyAddFunction_value_iff (first.mul last) (middle.mul last)).mp hrhs).symm)

theorem cauchyField (em : ∀ prop : Prop, prop ∨ ¬prop) :
    IsFieldFoundational cauchyQuotientTA.{u} zero.val one.val CauchyAdd CauchyMul := by
  obtain ⟨adds, addAssoc, addComm, addUnit⟩ := binaryLaws CauchyQuotient.add zero CauchyAdd
    cauchyAddFunction_value_iff CauchyQuotient.add_assoc CauchyQuotient.add_comm CauchyQuotient.add_zero
  obtain ⟨muls, mulAssoc, mulComm, mulUnit⟩ := binaryLaws CauchyQuotient.mul one CauchyMul
    cauchyMulFunction_value_iff CauchyQuotient.mul_assoc CauchyQuotient.mul_comm CauchyQuotient.mul_one
  refine ⟨⟨adds, zero.property, addAssoc, addComm, addUnit, ?_⟩, muls, one.property,
    mulAssoc, mulComm, mulUnit, cauchyDistributive, fun heq => zero_ne_one (Subtype.ext heq), ?_⟩
  · intro input hinput
    let arg : CauchyQuotient := ⟨input, hinput⟩
    exact ⟨_, arg.neg.property,
      (cauchyAddFunction_value_iff arg arg.neg).mpr (congrArg Subtype.val arg.add_neg.symm),
      (cauchyAddFunction_value_iff arg.neg arg).mpr (congrArg Subtype.val arg.neg_add.symm)⟩
  · intro input hinput hne
    let arg : Nonzero := ⟨input, mem_nonzeroTA_iff.mpr ⟨hinput, hne⟩⟩
    let result := inv em arg
    exact ⟨_, result.toClass.property,
      (cauchyMulFunction_value_iff arg.toClass result.toClass).mpr
        (congrArg Subtype.val (inverse_law em arg).1.symm),
      (cauchyMulFunction_value_iff result.toClass arg.toClass).mpr
        (congrArg Subtype.val (inverse_law em arg).2.symm)⟩

theorem cauchyTotalOrder (em : ∀ prop : Prop, prop ∨ ¬prop) :
    IsTotalOrderFoundational cauchyQuotientTA.{u} CauchyLE := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro input hinput
    exact (cauchyOrder_iff ⟨input, hinput⟩ ⟨input, hinput⟩).mpr (CauchyQuotient.le_refl _)
  · intro left right hleft hright forward reverse
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    exact congrArg Subtype.val (CauchyQuotient.le_antisymm ((cauchyOrder_iff first second).mp forward)
      ((cauchyOrder_iff second first).mp reverse))
  · intro left mid right hleft hmid hright hlm hmr
    let first : CauchyQuotient := ⟨left, hleft⟩
    let middle : CauchyQuotient := ⟨mid, hmid⟩
    let last : CauchyQuotient := ⟨right, hright⟩
    exact (cauchyOrder_iff first last).mpr (CauchyQuotient.le_trans
      ((cauchyOrder_iff first middle).mp hlm) ((cauchyOrder_iff middle last).mp hmr))
  · intro left right hleft hright
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    exact (CauchyQuotient.le_total em first second).imp (cauchyOrder_iff first second).mpr
      (cauchyOrder_iff second first).mpr

theorem cauchyOrderedField (em : ∀ prop : Prop, prop ∨ ¬prop) :
    IsOrderedFieldFoundational cauchyQuotientTA.{u} zero.val one.val CauchyAdd CauchyMul CauchyLE := by
  refine ⟨cauchyField em, cauchyTotalOrder em, ?_, ?_⟩
  · intro left right offset lhs rhs hleft hright hoffset hle hlhs hrhs
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    let shift : CauchyQuotient := ⟨offset, hoffset⟩
    obtain rfl := (cauchyAddFunction_value_iff first shift).mp hlhs
    obtain rfl := (cauchyAddFunction_value_iff second shift).mp hrhs
    exact (cauchyOrder_iff (first.add shift) (second.add shift)).mpr
      (CauchyQuotient.add_le_add_right ((cauchyOrder_iff first second).mp hle) shift)
  · intro left right product hleft hright hfirst hsecond hmul
    let first : CauchyQuotient := ⟨left, hleft⟩
    let second : CauchyQuotient := ⟨right, hright⟩
    obtain rfl := (cauchyMulFunction_value_iff first second).mp hmul
    exact (cauchyOrder_iff zero (first.mul second)).mpr (CauchyQuotient.mul_nonneg
      ((cauchyOrder_iff zero first).mp hfirst) ((cauchyOrder_iff zero second).mp hsecond))

def rationalEmbeddingFunction : ZFSet.{u} :=
  functionTriple rationalsTA cauchyQuotientTA rationalEmbeddingGraph

theorem rationalEmbeddingFunction_value_iff {input output : ZFSet.{u}} :
    FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction input output ↔
      ∃ membership : input ∈ rationalsTA, output = (rationalEmbedding input membership).val :=
  (functionValue_iff_graph rfl).trans mem_rationalEmbeddingGraph_iff

theorem rationalEmbeddingFunction_injective :
    InjectiveTriple rationalsTA cauchyQuotientTA rationalEmbeddingFunction.{u} := by
  refine ⟨⟨rationalEmbeddingGraph, rfl, rationalEmbeddingGraph_isFunc⟩, ?_⟩
  intro left right output hleft hright
  obtain ⟨hl, eql⟩ := rationalEmbeddingFunction_value_iff.mp hleft
  obtain ⟨hr, eqr⟩ := rationalEmbeddingFunction_value_iff.mp hright
  exact (rationalEmbedding_eq_iff hl hr).mp (Subtype.ext (eql.symm.trans eqr))

variable {left right result first second output : ZFSet.{u}}

theorem rationalEmbeddingFunction_add
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hr : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction right second)
    (hout : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction result output)
    (hsum : RatAdd left right result) : CauchyAdd first second output := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hright, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hr
  obtain ⟨hresult, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hout
  exact (cauchyAddFunction_value_iff (rationalEmbedding left hleft)
    (rationalEmbedding right hright)).mpr
    (congrArg Subtype.val (rationalEmbedding_add hleft hright hresult hsum).symm)

theorem rationalEmbeddingFunction_mul
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hr : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction right second)
    (hout : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction result output)
    (hprod : RatMul left right result) : CauchyMul first second output := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hright, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hr
  obtain ⟨hresult, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hout
  exact (cauchyMulFunction_value_iff (rationalEmbedding left hleft)
    (rationalEmbedding right hright)).mpr
    (congrArg Subtype.val (rationalEmbedding_mul hleft hright hresult hprod).symm)

theorem rationalEmbeddingFunction_neg
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hout : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction result output)
    (hneg : RatNeg left result) :
    FunctionValue cauchyQuotientTA cauchyQuotientTA cauchyNegFunction first output := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hresult, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hout
  exact (cauchyNegFunction_value_iff (rationalEmbedding left hleft)).mpr
    (congrArg Subtype.val (rationalEmbedding_neg hleft hresult hneg).symm)

theorem rationalEmbeddingFunction_sub
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hr : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction right second)
    (hout : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction result output)
    (hdiff : RatSub left right result) :
    FunctionValue classPairs cauchyQuotientTA cauchySubFunction (ZFSet.pair first second) output := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hright, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hr
  obtain ⟨hresult, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hout
  exact (cauchySubFunction_value_iff (rationalEmbedding left hleft)
    (rationalEmbedding right hright)).mpr
    (congrArg Subtype.val (rationalEmbedding_sub hleft hright hresult hdiff).symm)

theorem rationalEmbeddingFunction_inv
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hout : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction result output)
    (hinv : RatInv left result) :
    FunctionValue nonzeroTA nonzeroTA inverseFunction first output := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hresult, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hout
  obtain ⟨hin, hres, _⟩ := mem_ratInvGraph.mp hinv
  exact (inverseFunction_value_iff
    (Nonzero.ofClass _ (rationalEmbedding_ne_zero hleft (mem_ratNonzeroTA_iff.mp hin).2))
    (Nonzero.ofClass _ (rationalEmbedding_ne_zero hresult (mem_ratNonzeroTA_iff.mp hres).2))).mpr
    ((rationalEmbedding_mul hleft hresult ratOne_mem_rationalsTA
      (TA_PRO_00063_inverse_law hin hinv).1).trans rationalEmbedding_one)

theorem rationalEmbeddingFunction_le_iff
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hr : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction right second) :
    RatLE left right ↔ CauchyLE first second := by
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hright, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hr
  exact (rationalEmbedding_le_iff left right hleft hright).trans
    (cauchyOrder_iff (rationalEmbedding left hleft) (rationalEmbedding right hright)).symm

theorem rationalEmbeddingFunction_lt_iff
    (hl : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction left first)
    (hr : FunctionValue rationalsTA cauchyQuotientTA rationalEmbeddingFunction right second) :
    RatLT left right ↔ CauchyLE first second ∧ first ≠ second := by
  refine and_congr (rationalEmbeddingFunction_le_iff hl hr) (not_congr ?_)
  obtain ⟨hleft, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hl
  obtain ⟨hright, rfl⟩ := rationalEmbeddingFunction_value_iff.mp hr
  exact (rationalEmbedding_eq_iff hleft hright).symm.trans
    ⟨congrArg Subtype.val, fun heq => Subtype.ext heq⟩

theorem rationalEmbeddingFunction_orderedFieldTriple (em : ∀ prop : Prop, prop ∨ ¬prop) :
    IsOrderedFieldEmbeddingTriple rationalsTA.{u} cauchyQuotientTA ratZero ratOne zero.val one.val
      RatAdd RatMul CauchyAdd CauchyMul RatLE CauchyLE rationalEmbeddingFunction :=
  ⟨Dedekind.EmbeddingField.rationals_orderedField, cauchyOrderedField em,
    rationalEmbeddingFunction_injective,
    rationalEmbeddingFunction_value_iff.mpr ⟨ratZero_mem_rationalsTA, rfl⟩,
    rationalEmbeddingFunction_value_iff.mpr ⟨ratOne_mem_rationalsTA, rfl⟩,
    rationalEmbeddingFunction_add, rationalEmbeddingFunction_mul, rationalEmbeddingFunction_le_iff⟩

end TratadoAnalisis.Cauchy.Chapter09Field
