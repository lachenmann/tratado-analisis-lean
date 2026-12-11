import TratadoAnalisis.Cauchy.BoundedSequences
import TratadoAnalisis.Cauchy.Chapter08FractionCodes
import TratadoAnalisis.Cauchy.ConvergentIsCauchy

/-! Los datos efectivos suministrados realizan los grafos del capítulo 8. -/

namespace TratadoAnalisis.Cauchy.Chapter08EffectiveModuli

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Order (NatLETA_natEncode_iff)
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Cauchy.BoundedSequences
open TratadoAnalisis.Cauchy.CauchySequences
open TratadoAnalisis.Cauchy.Chapter08FractionCodes
open TratadoAnalisis.Cauchy.ConvergentIsCauchy
open TratadoAnalisis.Cauchy.RationalConvergence
open TratadoAnalisis.Cauchy.RationalDistance
open TratadoAnalisis.Cauchy.RationalSequences
open TratadoAnalisis.Rationals.AbsoluteValue
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.NoSupremumSqrtTwo
open TratadoAnalisis.Rationals.OrderDefinition
open TratadoAnalisis.Rationals.PositiveProducts
open TratadoAnalisis.Rationals.SqrtTwoSet
open TratadoAnalisis.Rationals.StrictOrder (ratZero_lt_one)
open TratadoAnalisis.Rationals.TotalOrder

/-- Un evaluador correcto del módulo para todos los nombres positivos. -/
def EvaluatesModulus (evaluate : FractionCodes → Nat) (mu : ZFSet.{u}) : Prop :=
  ∀ p : FractionCodes, ratClassOfCodes.{u} p ∈ positiveRationals →
    FunctionValue positiveRationals omegaTA mu (ratClassOfCodes p) (natEncode (evaluate p))

/-- Con el evaluador de convergencia suministrado, se evalúa en ε/2. -/
def inducedCauchyModulusCodes (evaluate : FractionCodes → Nat) (e : FractionCodes) : Nat :=
  evaluate (halfFractionCodes e)

theorem inducedCauchyModulusCodes_spec {q l mu : ZFSet.{u}} {evaluate : FractionCodes → Nat}
    (hmu : IsConvergenceModulus q l mu) (hEvaluate : EvaluatesModulus evaluate mu) :
    IsCauchyModulus q (cauchyModulusOfConvergence mu) ∧
      EvaluatesModulus (inducedCauchyModulusCodes evaluate) (cauchyModulusOfConvergence mu) := by
  refine ⟨TA_THM_00059_induced_cauchy_modulus hmu, ?_⟩
  intro e he
  have hdiv := halfFractionCodes_spec.{u} e
  have hpos := mem_positiveRationals_iff.mp he
  have heta := mem_positiveRationals_iff.mpr ⟨ratClassOfCodes_mem (halfFractionCodes e),
    ratDiv_positive hpos.1 ratTwoTA_mem_rationalsTA hpos.2 ratZero_lt_two_local hdiv⟩
  exact (cauchyModulusOfConvergence_value_iff hmu.2.2.1 he heta hdiv).mpr
    (hEvaluate (halfFractionCodes e) heta)

/-- Un evaluador correcto de los términos en los índices codificados. -/
def EvaluatesSequence (terms : Nat → FractionCodes) (q : ZFSet.{u}) : Prop :=
  ∀ n : Nat, SequenceValue q (natEncode n) (ratClassOfCodes.{u} (terms n))

private def absCodes (p : FractionCodes) : FractionCodes :=
  if compareRatCodes p (negFractionCodes p) = .lt then negFractionCodes p else p

private theorem absCodes_spec (p : FractionCodes) :
    RatAbs (ratClassOfCodes.{u} p) (ratClassOfCodes (absCodes p)) := by
  have hp := ratClassOfCodes_mem.{u} p
  have hn := ratClassOfCodes_mem.{u} (negFractionCodes p)
  have hneg := negFractionCodes_spec.{u} p
  unfold absCodes
  cases h : compareRatCodes p (negFractionCodes p) with
  | lt =>
    rw [if_pos rfl]
    exact ⟨_, hneg, hn, Or.inr rfl,
      ((TA_PRO_00172_compare_codes_spec.{u} _ _ .lt).mp h).1, ratLE_refl hn⟩
  | eq =>
    rw [if_neg (by decide)]
    have he := (TA_PRO_00172_compare_codes_spec.{u} _ _ .eq).mp h
    exact ⟨_, hneg, hp, Or.inl rfl, ratLE_refl hp, by
      rw [← he]
      exact ratLE_refl hp⟩
  | gt =>
    rw [if_neg (by decide)]
    exact ⟨_, hneg, hp, Or.inl rfl, ratLE_refl hp,
      ((TA_PRO_00172_compare_codes_spec.{u} _ _ .gt).mp h).1⟩

private def initialAbsSumCodes (terms : Nat → FractionCodes) : Nat → FractionCodes
  | 0 => fractionOfNat 0
  | n + 1 => addFractionCodes (initialAbsSumCodes terms n) (absCodes (terms n))

private theorem initialAbsSumCodes_spec {q : ZFSet.{u}} {terms : Nat → FractionCodes}
    (hq : q ∈ rationalSequences) (hTerms : EvaluatesSequence terms q) (N : Nat) :
    InitialBound q (natEncode N) (ratClassOfCodes (initialAbsSumCodes terms N)) := by
  induction N with
  | zero =>
    change InitialBound q (natEncode 0) (ratClassOfCodes (fractionOfNat 0))
    rw [ratClassOfCodes_zero]
    refine ⟨ratZero_mem_rationalsTA, ratLE_refl ratZero_mem_rationalsTA, ?_⟩
    intro n hn hle hne _ _ _ _
    obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hn
    have hj := Nat.eq_zero_of_le_zero ((NatLETA_natEncode_iff j 0).mp hle)
    exact (hne (congrArg (fun k : Nat => (natEncode k : ZFSet.{u})) hj)).elim
  | succ k hk =>
    have hAbs := absCodes_spec.{u} (terms k)
    have hsum := addFractionCodes_spec.{u} (initialAbsSumCodes terms k) (absCodes (terms k))
    have hBounds := ratAdd_nonnegative_bounds hk.1 (ratAbs_mem hAbs).2
      hk.2.1 (ratAbs_nonnegative hAbs) hsum
    refine ⟨ratClassOfCodes_mem _, hBounds.1, ?_⟩
    intro n hn hle hne x a hx ha
    obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hn
    have hjle := (NatLETA_natEncode_iff j (k + 1)).mp hle
    have hjne : j ≠ k + 1 := fun e => hne (congrArg (fun i : Nat => (natEncode i : ZFSet.{u})) e)
    have hjk : j ≤ k := by omega
    rcases Nat.lt_or_eq_of_le hjk with hj | rfl
    · have hjne' : (natEncode j : ZFSet.{u}) ≠ natEncode k :=
        fun e => (Nat.ne_of_lt hj) (natEncode_injective e)
      apply ratLE_trans (ratAbs_mem ha).2 hk.1 (ratClassOfCodes_mem _)
        (hk.2.2 _ hn ((NatLETA_natEncode_iff j k).mpr hjk) hjne' _ _ hx ha) hBounds.2.1
    · have hx' := sequenceValue_unique hq hn hx (hTerms j)
      subst x
      rw [ratAbs_unique ha hAbs]
      exact hBounds.2.2

/-- A partir de N = μ(1), se suma el segmento inicial y la cota de la cola. -/
def cauchyBoundCodes (terms : Nat → FractionCodes) (evaluate : FractionCodes → Nat) :
    FractionCodes :=
  let N := evaluate (fractionOfNat 1)
  addFractionCodes (initialAbsSumCodes terms N)
    (addFractionCodes (fractionOfNat 1) (absCodes (terms N)))

theorem cauchyBoundCodes_spec {q mu : ZFSet.{u}} {terms : Nat → FractionCodes}
    {evaluate : FractionCodes → Nat} (hmu : IsCauchyModulus q mu)
    (hTerms : EvaluatesSequence terms q) (hEvaluate : EvaluatesModulus evaluate mu) :
    let B := ratClassOfCodes.{u} (cauchyBoundCodes terms evaluate)
    B ∈ rationalsTA ∧ RatLE ratZero B ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA →
      ∀ x a : ZFSet.{u}, SequenceValue q n x → RatAbs x a → RatLE a B := by
  let N := evaluate (fractionOfNat 1)
  let mCode := initialAbsSumCodes terms N
  let aCode := absCodes (terms N)
  let tCode := addFractionCodes (fractionOfNat 1) aCode
  let bCode := addFractionCodes mCode tCode
  have hN := natEncode_mem_omegaTA.{u} N
  have hOne : (ratOne : ZFSet.{u}) ∈ positiveRationals :=
    mem_positiveRationals_iff.mpr ⟨ratOne_mem_rationalsTA, ratZero_lt_one⟩
  have hv : FunctionValue positiveRationals omegaTA mu ratOne (natEncode N) := by
    simpa only [ratClassOfCodes_one] using
      hEvaluate (fractionOfNat 1) (ratClassOfCodes_one.{u}.symm ▸ hOne)
  have ht := hmu.2.2 _ _ hOne hv
  have hInit := initialAbsSumCodes_spec hmu.1 hTerms N
  have hy := hTerms N
  have hyQ := ratClassOfCodes_mem.{u} (terms N)
  have hAbs := absCodes_spec.{u} (terms N)
  have hAbsQ := (ratAbs_mem hAbs).2
  have hTsum : RatAdd (ratOne : ZFSet.{u}) (ratClassOfCodes aCode) (ratClassOfCodes tCode) := by
    simpa only [ratClassOfCodes_one] using addFractionCodes_spec.{u} (fractionOfNat 1) aCode
  have hT := ratAdd_nonnegative_bounds ratOne_mem_rationalsTA hAbsQ
    ratZero_lt_one.1 (ratAbs_nonnegative hAbs) hTsum
  have hsum := addFractionCodes_spec.{u} mCode tCode
  have hTQ := ratClassOfCodes_mem.{u} tCode
  have hBQ := ratClassOfCodes_mem.{u} bCode
  have hBound := ratAdd_nonnegative_bounds hInit.1 hTQ hInit.2.1 hT.1 hsum
  change ratClassOfCodes.{u} bCode ∈ rationalsTA ∧ RatLE ratZero (ratClassOfCodes bCode) ∧ _
  refine ⟨hBQ, hBound.1, ?_⟩
  intro n hn x a hx ha
  have haQ := (ratAbs_mem ha).2
  obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hn
  rcases Nat.lt_or_ge j N with hj | hj
  · have hne : (natEncode j : ZFSet.{u}) ≠ natEncode N :=
      fun e => (Nat.ne_of_lt hj) (natEncode_injective e)
    exact ratLE_trans haQ hInit.1 hBQ
      (hInit.2.2 _ hn ((NatLETA_natEncode_iff j N).mpr hj.le) hne _ _ hx ha) hBound.2.1
  · have hxQ := sequenceValue_mem hmu.1 hx
    obtain ⟨d, hd, hdlt⟩ := ht _ _ hn hN ((NatLETA_natEncode_iff N j).mpr hj)
      (natLE_refl_local hN) _ _ hx hy
    have hdQ := distance_mem hd
    obtain ⟨s, hs, hdsum⟩ := ratAdd_exists hdQ hAbsQ
    have htri := distance_triangle hxQ hyQ ratZero_mem_rationalsTA hd
      ((distance_zero_right_iff_abs hyQ).mpr hAbs) ((distance_zero_right_iff_abs hxQ).mpr ha) hdsum
    have hsT := ratLT_add_right_local hdQ ratOne_mem_rationalsTA hAbsQ hdlt hdsum hTsum
    exact ratLE_trans haQ hTQ hBQ (ratLE_trans haQ hs hTQ htri hsT.1) hBound.2.2

end TratadoAnalisis.Cauchy.Chapter08EffectiveModuli
