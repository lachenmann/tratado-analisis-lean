import Lean
import TratadoAnalisis.Cauchy.Chapter08Bisection
import TratadoAnalisis.Cauchy.Chapter08EffectiveModuli
import TratadoAnalisis.Cauchy.Chapter08Width

/-! La ejecución sobre nombres y sus puentes al capítulo 8 certificado. -/

universe u

open TratadoAnalisis.Cauchy.Bisection
open TratadoAnalisis.Cauchy.BisectionWidths
open TratadoAnalisis.Cauchy.CauchySequences (IsCauchyModulus PairTailProperty)
open TratadoAnalisis.Cauchy.Chapter08Bisection
open TratadoAnalisis.Cauchy.Chapter08EffectiveModuli
open TratadoAnalisis.Cauchy.Chapter08FractionCodes
open TratadoAnalisis.Cauchy.Chapter08Width
open TratadoAnalisis.Cauchy.RationalConvergence (WithinDistance)
open TratadoAnalisis.Cauchy.RationalSequences (SequenceValue)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Naturals.ArithmeticBridge (natEncode)
open TratadoAnalisis.Rationals.Additive (ratZero)
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

private def samePair (a b : FractionCodes × FractionCodes) : Bool :=
  (compareRatCodes a.1 b.1 == .eq) && (compareRatCodes a.2 b.2 == .eq)

private def threeHalves : FractionCodes := ⟨(3, 0), (2, 0), by decide⟩
private def fiveQuarters : FractionCodes := ⟨(5, 0), (4, 0), by decide⟩
private def elevenEighths : FractionCodes := ⟨(11, 0), (8, 0), by decide⟩
private def negativeDenominatorOne : FractionCodes := ⟨(0, 2), (0, 2), by decide⟩

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval [samePair (bisectStepCodes (fractionOfNat 2, fractionOfNat 0))
          (fractionOfNat 1, fractionOfNat 0),
       samePair (bisectStatesCodes 0) (fractionOfNat 1, fractionOfNat 2),
       samePair (bisectStatesCodes 1) (fractionOfNat 1, threeHalves),
       samePair (bisectStatesCodes 2) (fiveQuarters, threeHalves),
       samePair (bisectStatesCodes 3) (elevenEighths, threeHalves)]

example (p : FractionCodes × FractionCodes) :
    FunctionValue BisectSpace BisectSpace bisectFunction
      (fractionPairValue.{u} p) (fractionPairValue (bisectStepCodes p)) :=
  bisectStepCodes_value p

example (n : Nat) :
    fractionPairValue.{u} (bisectIterateCodes (negativeDenominatorOne, fractionOfNat 2) n) =
      fractionPairValue (bisectStatesCodes n) := by
  have h : ratClassOfCodes.{u} negativeDenominatorOne = ratClassOfCodes (fractionOfNat 1) :=
    (TA_PRO_00172_compare_codes_spec negativeDenominatorOne (fractionOfNat 1) .eq).mp rfl
  apply bisectIterateCodes_congr
  change ZFSet.pair (ratClassOfCodes.{u} negativeDenominatorOne) (ratClassOfCodes (fractionOfNat 2)) =
    ZFSet.pair (ratClassOfCodes (fractionOfNat 1)) (ratClassOfCodes (fractionOfNat 2))
  rw [h]

example (n : Nat) :
    SequenceValue lowerBisection (natEncode n : ZFSet.{u}) (ratClassOfCodes (bisectStatesCodes n).1) ∧
    SequenceValue upperBisection (natEncode n : ZFSet.{u}) (ratClassOfCodes (bisectStatesCodes n).2) :=
  bisectStatesCodes_sequenceValues n

/-- info: [0, 1, 2, 3] -/
#guard_msgs in
#eval [firstWidthIndex (fractionOfNat 2), firstWidthIndex (fractionOfNat 1),
       firstWidthIndex (dyadicFraction 1), firstWidthIndex (dyadicFraction 2)]

/- La composición se evalúa con el programa de convergencia suministrado. -/
example : inducedCauchyModulusCodes (fun e => if compareRatCodes e (fractionOfNat 1) = .eq
    then 4 else 9) (fractionOfNat 2) = 4 := rfl

example : compareRatCodes (cauchyBoundCodes (fun _ => negFractionCodes (fractionOfNat 3))
    (fun _ => 2)) (fractionOfNat 10) = .eq := rfl

example (e : FractionCodes) (he : RatLT (ratZero : ZFSet.{u}) (ratClassOfCodes e)) :
    compareRatCodes (dyadicFraction (firstWidthIndex e)) e = .lt ∧
      ∀ k, k < firstWidthIndex e → compareRatCodes (dyadicFraction k) e ≠ .lt :=
  ⟨(firstWidthIndex_compare e he).1, (firstWidthIndex_compare e he).2.2⟩

example (e : FractionCodes) (he : RatLT (ratZero : ZFSet.{u}) (ratClassOfCodes e)) :
    firstWidthIndex e = 0 ↔ compareRatCodes (dyadicFraction 0) e = .lt := by
  obtain ⟨hfound, _, hmin⟩ := firstWidthIndex_compare e he
  constructor
  · intro h
    simpa only [h] using hfound
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun hlt => hmin 0 hlt h))

example (e : FractionCodes) (he : RatLT (ratZero : ZFSet.{u}) (ratClassOfCodes e)) :
    PairTailProperty lowerBisection (natEncode (firstWidthIndex e))
      (fun x y => WithinDistance x y (ratClassOfCodes.{u} e)) :=
  firstWidthIndex_cauchy_tail e he

example : IsCauchyModulus (lowerBisection : ZFSet.{u}) bisectionCauchyModulus :=
  bisectionCauchyModulus_isModulus

/- El comparador histórico trae imports más amplios. El recorrido comprueba
   los tipos y valores de las constantes empleadas por las pruebas. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let cauchyPrefix := "TratadoAnalisis.Cauchy."
  let chapterModules := (#["RationalSequences", "SequenceOperations", "RationalDistance",
      "RationalConvergence", "CauchySequences", "ConvergentIsCauchy", "BoundedSequences",
      "Bisection", "BisectionInvariants", "BisectionWidths", "SequentialIncompleteness",
      "Chapter08FractionCodes", "Chapter08Bisection", "Chapter08Width", "Chapter08EffectiveModuli"]
      : Array String).map (cauchyPrefix ++ ·)
  let mut pending := #[``bisectStepCodes_value, ``bisectIterateCodes_congr,
    ``bisectStatesCodes_sequenceValues, ``firstWidthIndex_minimal, ``firstWidthIndex_cauchy_tail,
    ``nat_mul_bisectWidth_le_one, ``bisectionCauchyModulus_isModulus,
    ``inducedCauchyModulusCodes_spec, ``cauchyBoundCodes_spec,
    ``TratadoAnalisis.Cauchy.SequentialIncompleteness.TA_THM_00061_bisection_cauchy_no_limit]
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if !visited.contains n then
      visited := visited.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner.startsWith "TratadoAnalisis.Dedekind." ||
          owner.startsWith "TratadoAnalisis.Chapter7_0010." ||
          (owner.startsWith cauchyPrefix && !chapterModules.contains owner) ||
          owner.startsWith "Mathlib.Data.Real." || n == `Real || n.toString.startsWith "Real." then
        throwError "Chapter 8 uses {n} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some declaration := env.find? n | throwError "Cannot inspect {n}"
        for dependency in declaration.getUsedConstantsAsSet do
          pending := pending.push dependency


#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.fractionPairValue
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStepCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStepCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStepCodes_value
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStepCodes_congr
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectIterateCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectIterateCodes_congr
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStatesCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStatesCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStatesCodes_iff
#print axioms TratadoAnalisis.Cauchy.Chapter08Bisection.bisectStatesCodes_sequenceValues

#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.EvaluatesModulus
#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.inducedCauchyModulusCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.inducedCauchyModulusCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.EvaluatesSequence
#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.cauchyBoundCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08EffectiveModuli.cauchyBoundCodes_spec

#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.fractionOfNat
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.dyadicFraction
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.addFractionCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.mulFractionCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.negFractionCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.halfFractionCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.midpointFractionCodes
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.ratClassOfCodes_fractionOfNat
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.ratClassOfCodes_zero
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.ratClassOfCodes_one
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.ratClassOfCodes_two
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.addFractionCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.mulFractionCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.negFractionCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.dyadicFraction_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.halfFractionCodes_spec
#print axioms TratadoAnalisis.Cauchy.Chapter08FractionCodes.midpointFractionCodes_spec

#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex_compare
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex_congr
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.dyadicFraction_eq_width
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.nat_mul_bisectWidth_le_one
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.compare_dyadic_iff_width_lt
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex_minimal
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex_widths_small
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.firstWidthIndex_cauchy_tail
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.bisectionCauchyModulus
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.bisectionCauchyModulus_value
#print axioms TratadoAnalisis.Cauchy.Chapter08Width.bisectionCauchyModulus_isModulus
