import TratadoAnalisis.Cauchy.Chapter08EffectiveModuli
import TratadoAnalisis.Cauchy.Inverse

namespace TratadoAnalisis.Cauchy.Chapter09SafeReciprocal

universe u

open Chapter08EffectiveModuli Chapter08FractionCodes RationalSequences
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Recursion (mem_cartesianProductFoundational)
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.Field
open TratadoAnalisis.Rationals.IntegerPrep

def safeReciprocalFunction : ZFSet.{u} :=
  functionOfRelation rationalSequences rationalSequences
    (fun input output => output = safeReciprocal input)

theorem safeReciprocalFunction_isFunction :
    IsFunctionTriple rationalSequences rationalSequences safeReciprocalFunction.{u} :=
  ⟨mapGraph rationalSequences rationalSequences safeReciprocal, rfl,
    mapGraph_isFunc (fun _ hseq => safeReciprocal_mem hseq)⟩

theorem safeReciprocalFunction_value_iff {input output : ZFSet.{u}}
    (hseq : input ∈ rationalSequences) :
    FunctionValue rationalSequences rationalSequences safeReciprocalFunction input output ↔
      output = safeReciprocal input := by
  unfold safeReciprocalFunction
  rw [functionOfRelation_value_iff]
  exact ⟨fun hval => hval.2.2, fun heq => ⟨hseq, heq.symm ▸ safeReciprocal_mem hseq, heq⟩⟩

theorem compareRatCodes_zero_iff (input : FractionCodes) :
    compareRatCodes input (fractionOfNat 0) = .eq ↔ input.num.1 = input.num.2 := by
  have hcompare : compareRatCodes input (fractionOfNat 0) = .eq ↔
      ratClassOfCodes.{0} input = ratClassOfCodes (fractionOfNat 0) :=
    TA_PRO_00172_compare_codes_spec input (fractionOfNat 0) .eq
  rw [hcompare, ratClassOfCodes_eq_iff_products]
  simp only [fractionOfNat, mulIntCodes, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero,
    Nat.zero_add]
  exact TA_PRO_00038_natEncode_class_eq_iff input.num.1 input.num.2 0 0

def safeInvCodes (input : FractionCodes) : FractionCodes :=
  if hzero : compareRatCodes input (fractionOfNat 0) = .eq then fractionOfNat 0
  else ⟨input.den, input.num, fun heq => hzero ((compareRatCodes_zero_iff input).mpr heq)⟩

theorem safeInvCodes_zero {input : FractionCodes} (hzero : ratClassOfCodes.{u} input = ratZero) :
    ratClassOfCodes.{u} (safeInvCodes input) = ratZero := by
  have hcmp := (TA_PRO_00172_compare_codes_spec.{u} input (fractionOfNat 0) .eq).mpr hzero
  rw [safeInvCodes, dif_pos hcmp, ratClassOfCodes_zero]

theorem nonzeroIntegerCode (input : Nat × Nat) (hne : input.1 ≠ input.2) :
    intClassOfCodes.{u} input ∈ intNonzeroTA := by
  refine mem_intNonzeroTA_iff.mpr ⟨intClass_mem_integersTA
    (mem_cartesianProductFoundational.mpr
      ⟨natEncode_mem_omegaTA input.1, natEncode_mem_omegaTA input.2⟩), ?_⟩
  exact fun heq => hne ((TA_PRO_00038_natEncode_class_eq_iff input.1 input.2 0 0).mp heq)

theorem safeInvCodes_nonzero {input : FractionCodes} (hne : ratClassOfCodes.{u} input ≠ ratZero) :
    RatInv (ratClassOfCodes.{u} input) (ratClassOfCodes (safeInvCodes input)) := by
  have hcmp : compareRatCodes input (fractionOfNat 0) ≠ .eq :=
    fun heq => hne ((TA_PRO_00172_compare_codes_spec.{u} input (fractionOfNat 0) .eq).mp heq)
  rw [safeInvCodes, dif_neg hcmp]
  exact ratInvGraph_classes
    (nonzeroIntegerCode input.num (fun heq => hcmp ((compareRatCodes_zero_iff input).mpr heq)))
    (nonzeroIntegerCode input.den input.den_ne)

theorem safeInvCodes_spec (input : FractionCodes) :
    RatSafeInv (ratClassOfCodes.{u} input) (ratClassOfCodes (safeInvCodes input)) := by
  have hcmp : compareRatCodes input (fractionOfNat 0) = .eq ↔ ratClassOfCodes.{u} input = ratZero :=
    TA_PRO_00172_compare_codes_spec input (fractionOfNat 0) .eq
  by_cases hzero : compareRatCodes input (fractionOfNat 0) = .eq
  · exact Or.inr ⟨hcmp.mp hzero, safeInvCodes_zero (hcmp.mp hzero)⟩
  · exact Or.inl (safeInvCodes_nonzero (fun heq => hzero (hcmp.mpr heq)))

theorem safeInvCodes_congr {left right : FractionCodes}
    (heq : ratClassOfCodes.{u} left = ratClassOfCodes right) :
    ratClassOfCodes.{u} (safeInvCodes left) = ratClassOfCodes (safeInvCodes right) := by
  have hcmp : compareRatCodes left (fractionOfNat 0) = .eq ↔ ratClassOfCodes.{u} left = ratZero :=
    TA_PRO_00172_compare_codes_spec left (fractionOfNat 0) .eq
  by_cases hzero : compareRatCodes left (fractionOfNat 0) = .eq
  · exact (safeInvCodes_zero (hcmp.mp hzero)).trans
      (safeInvCodes_zero (heq.symm.trans (hcmp.mp hzero))).symm
  · have hne : ratClassOfCodes.{u} left ≠ ratZero := fun hz => hzero (hcmp.mpr hz)
    apply RatInv_unique (mem_ratNonzeroTA_iff.mpr ⟨ratClassOfCodes_mem left, hne⟩)
      (safeInvCodes_nonzero hne)
    rw [heq]
    exact safeInvCodes_nonzero (fun hz => hne (heq.trans hz))

def safeReciprocalCodes (terms : Nat → FractionCodes) (index : Nat) : FractionCodes :=
  safeInvCodes (terms index)

theorem safeReciprocalCodes_spec {terms : Nat → FractionCodes} {input : ZFSet.{u}}
    (hseq : input ∈ rationalSequences) (hterms : EvaluatesSequence terms input) :
    EvaluatesSequence (safeReciprocalCodes terms) (safeReciprocal input) :=
  fun index => (safeReciprocal_value_iff hseq (natEncode_mem_omegaTA index) (hterms index)
    (ratClassOfCodes_mem (safeInvCodes (terms index)))).mpr (safeInvCodes_spec (terms index))

end TratadoAnalisis.Cauchy.Chapter09SafeReciprocal
