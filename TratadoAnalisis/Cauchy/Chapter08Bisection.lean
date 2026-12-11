import TratadoAnalisis.Cauchy.Chapter08FractionCodes

/-! Bisección ejecutable sobre nombres racionales y acuerdo con la recursión conjuntista. -/

namespace TratadoAnalisis.Cauchy.Chapter08Bisection

universe u

open TratadoAnalisis.Cauchy.Bisection
open TratadoAnalisis.Cauchy.Chapter08FractionCodes
open TratadoAnalisis.Cauchy.RationalSequences (SequenceValue)
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue functionValue_iff_graph)
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Foundational (omegaTA succ)
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo (ratTwoTA)
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

/-- Par conjuntista representado por los dos nombres. -/
def fractionPairValue (p : FractionCodes × FractionCodes) : ZFSet.{u} :=
  ZFSet.pair (ratClassOfCodes p.1) (ratClassOfCodes p.2)

private theorem fractionPairValue_mem (p : FractionCodes × FractionCodes) :
    fractionPairValue.{u} p ∈ BisectSpace :=
  mem_cartesianProductFoundational.mpr ⟨ratClassOfCodes_mem p.1, ratClassOfCodes_mem p.2⟩

/-- El caso complementario se toma cuando la comparación no devuelve `.lt`. -/
def bisectStepCodes (p : FractionCodes × FractionCodes) : FractionCodes × FractionCodes :=
  let m := midpointFractionCodes p.1 p.2
  if compareRatCodes (mulFractionCodes m m) (fractionOfNat 2) = .lt then (m, p.2) else (p.1, m)

theorem bisectStepCodes_spec (p : FractionCodes × FractionCodes) :
    BisectStep (fractionPairValue.{u} p) (fractionPairValue (bisectStepCodes p)) := by
  let m := midpointFractionCodes p.1 p.2
  let s := mulFractionCodes m m
  have hcmp : compareRatCodes s (fractionOfNat 2) = .lt ↔
      RatLT (ratClassOfCodes.{u} s) ratTwoTA := by
    have h := TA_PRO_00172_compare_codes_spec.{u} s (fractionOfNat 2) .lt
    change compareRatCodes s (fractionOfNat 2) = .lt ↔
      RatLT (ratClassOfCodes.{u} s) (ratClassOfCodes (fractionOfNat 2)) at h
    rwa [ratClassOfCodes_two] at h
  refine ⟨_, _, ratClassOfCodes m, ratClassOfCodes s,
    ratClassOfCodes_mem p.1, ratClassOfCodes_mem p.2, rfl,
    midpointFractionCodes_spec p.1 p.2, mulFractionCodes_spec m m, ?_⟩
  by_cases hl : compareRatCodes s (fractionOfNat 2) = .lt
  · refine Or.inl ⟨hcmp.mp hl, ?_⟩
    change fractionPairValue (if compareRatCodes s (fractionOfNat 2) = .lt
      then (m, p.2) else (p.1, m)) = _
    rw [if_pos hl]
    rfl
  · refine Or.inr ⟨fun h => hl (hcmp.mpr h), ?_⟩
    change fractionPairValue (if compareRatCodes s (fractionOfNat 2) = .lt
      then (m, p.2) else (p.1, m)) = _
    rw [if_neg hl]
    rfl

/-- Acuerdo con el triple certificado sobre todo el producto de racionales. -/
theorem bisectStepCodes_value (p : FractionCodes × FractionCodes) :
    FunctionValue BisectSpace BisectSpace bisectFunction
      (fractionPairValue.{u} p) (fractionPairValue (bisectStepCodes p)) :=
  (functionValue_iff_graph (G := bisectStepGraph) rfl).mpr
    (mem_bisectStepGraph_iff.mpr
      ⟨fractionPairValue_mem p, fractionPairValue_mem _, bisectStepCodes_spec p⟩)

/-- La unicidad del paso certificado transporta la igualdad de clases. -/
theorem bisectStepCodes_congr {p q : FractionCodes × FractionCodes}
    (h : fractionPairValue.{u} p = fractionPairValue q) :
    fractionPairValue.{u} (bisectStepCodes p) = fractionPairValue (bisectStepCodes q) := by
  have hp : BisectStep (fractionPairValue.{u} q) (fractionPairValue (bisectStepCodes p)) := by
    rw [← h]
    exact bisectStepCodes_spec p
  exact bisectStep_unique hp (bisectStepCodes_spec q)

def bisectIterateCodes (p : FractionCodes × FractionCodes) : Nat → FractionCodes × FractionCodes
  | 0 => p
  | n + 1 => bisectStepCodes (bisectIterateCodes p n)

theorem bisectIterateCodes_congr {p q : FractionCodes × FractionCodes}
    (h : fractionPairValue.{u} p = fractionPairValue q) (n : Nat) :
    fractionPairValue.{u} (bisectIterateCodes p n) = fractionPairValue (bisectIterateCodes q n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact bisectStepCodes_congr ih

def bisectStatesCodes (n : Nat) : FractionCodes × FractionCodes :=
  bisectIterateCodes (fractionOfNat 1, fractionOfNat 2) n

theorem bisectStatesCodes_spec (n : Nat) :
    BisectAt (natEncode n : ZFSet.{u})
      (ratClassOfCodes (bisectStatesCodes n).1) (ratClassOfCodes (bisectStatesCodes n).2) := by
  induction n with
  | zero =>
    change BisectAt ∅ (ratClassOfCodes (fractionOfNat 1)) (ratClassOfCodes (fractionOfNat 2))
    rw [ratClassOfCodes_one, ratClassOfCodes_two]
    exact bisectAt_zero
  | succ n ih =>
    rw [natEncode_succ]
    have hstep := (functionValue_iff_graph (G := bisectStepGraph) rfl).mp
      (bisectStepCodes_value.{u} (bisectStatesCodes n))
    exact globalRecursionGraph_succ bisectInitial_mem bisectStepGraph_isFunc
      (natEncode_mem_omegaTA n) ih hstep

theorem bisectStatesCodes_iff (n : Nat) {x y : ZFSet.{u}} :
    BisectAt (natEncode n) x y ↔
      x = ratClassOfCodes (bisectStatesCodes n).1 ∧ y = ratClassOfCodes (bisectStatesCodes n).2 := by
  constructor
  · intro h
    exact bisectAt_unique (natEncode_mem_omegaTA n) h (bisectStatesCodes_spec n)
  · rintro ⟨rfl, rfl⟩
    exact bisectStatesCodes_spec n

theorem bisectStatesCodes_sequenceValues (n : Nat) :
    SequenceValue lowerBisection (natEncode n : ZFSet.{u}) (ratClassOfCodes (bisectStatesCodes n).1) ∧
    SequenceValue upperBisection (natEncode n : ZFSet.{u}) (ratClassOfCodes (bisectStatesCodes n).2) :=
  bisectAt_values (natEncode_mem_omegaTA n) (bisectStatesCodes_spec n)

end TratadoAnalisis.Cauchy.Chapter08Bisection
