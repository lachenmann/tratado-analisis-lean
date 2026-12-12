import TratadoAnalisis.Cauchy.Chapter08EffectiveModuli
import TratadoAnalisis.Cauchy.RationalEnumeration
import TratadoAnalisis.Foundations.FunctionInverse

/-! §§10.2.1–6. Realización sobre ω de los códigos finitos y lectura efectiva de la
enumeración racional histórica. Los grafos se separan sin elegir inversas de natEncode. -/

namespace TratadoAnalisis.Cauchy.Chapter10Enumeration

universe u

open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Foundations.FunctionInverse Foundations.FunctionSpace Foundations.FunctionTriple
open Foundations.RelationalFunctions Foundations.UnaryQuotient
open Integers.Construction Rationals.IntegerPrep Rationals.Construction
open Rationals.ExecutableTrichotomy Chapter08EffectiveModuli

abbrev naturalPairs : ZFSet.{u} := cartesianProductFoundational omegaTA omegaTA

def encodedPair (p : Nat × Nat) : ZFSet.{u} :=
  ZFSet.pair (natEncode p.1) (natEncode p.2)

theorem encodedPair_mem (p : Nat × Nat) : encodedPair.{u} p ∈ naturalPairs :=
  mem_cartesianProductFoundational.mpr ⟨natEncode_mem_omegaTA _, natEncode_mem_omegaTA _⟩

private theorem encodedPair_injective : Function.Injective encodedPair.{u} := by
  intro p q h
  obtain ⟨hx, hy⟩ := ZFSet.pair_injective h
  exact Prod.ext (natEncode_injective hx) (natEncode_injective hy)

private theorem encodedPair_surjective {p : ZFSet.{u}} (hp : p ∈ naturalPairs) :
    ∃ ab : Nat × Nat, encodedPair ab = p := by
  obtain ⟨x, hx, y, hy, rfl⟩ := (ZFSet.mem_sep.mp hp).2
  obtain ⟨a, rfl⟩ := exists_natEncode_eq_of_mem hx
  obtain ⟨b, rfl⟩ := exists_natEncode_eq_of_mem hy
  exact ⟨(a,b), rfl⟩

def pairCodeFunction : ZFSet.{u} :=
  functionOfRelation naturalPairs omegaTA (fun p n =>
    ∃ ab : Nat × Nat, p = encodedPair ab ∧ n = natEncode (pairCode ab.1 ab.2))

theorem pairCodeFunction_value_iff (ab : Nat × Nat) {n : ZFSet.{u}} :
    FunctionValue naturalPairs omegaTA pairCodeFunction (encodedPair ab) n ↔
      n = natEncode (pairCode ab.1 ab.2) := by
  unfold pairCodeFunction
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, cd, h, rfl⟩
    rw [encodedPair_injective h]
  · rintro rfl
    exact ⟨encodedPair_mem _, natEncode_mem_omegaTA _, ab, rfl, rfl⟩

theorem pairCodeFunction_injective :
    InjectiveTriple naturalPairs omegaTA pairCodeFunction.{u} := by
  unfold pairCodeFunction
  constructor
  · apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro p hp
    obtain ⟨ab, rfl⟩ := encodedPair_surjective hp
    refine ⟨_, ⟨natEncode_mem_omegaTA _, ab, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, cd, h, rfl⟩
    rw [encodedPair_injective h]
  · intro p q n hp hq
    obtain ⟨_, _, ab, rfl, rfl⟩ := functionOfRelation_value_iff.mp hp
    obtain ⟨_, _, cd, rfl, h⟩ := functionOfRelation_value_iff.mp hq
    exact congrArg encodedPair (pairCode_injective (natEncode_injective h))

private def onOmega (B : ZFSet.{u}) (f : Nat → ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation omegaTA B (fun n y => ∃ k : Nat, n = natEncode k ∧ y = f k)

private theorem onOmega_isFunction {B : ZFSet.{u}} {f : Nat → ZFSet.{u}}
    (hf : ∀ k, f k ∈ B) : IsFunctionTriple omegaTA B (onOmega B f) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro n hn
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  refine ⟨f k, ⟨hf k, k, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, j, h, rfl⟩
  rw [natEncode_injective h]

private theorem onOmega_value_iff {B y : ZFSet.{u}} {f : Nat → ZFSet.{u}}
    (hf : ∀ k, f k ∈ B) (k : Nat) :
    FunctionValue omegaTA B (onOmega B f) (natEncode k) y ↔ y = f k := by
  unfold onOmega
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, j, h, rfl⟩
    rw [natEncode_injective h]
  · rintro rfl
    exact ⟨natEncode_mem_omegaTA _, hf k, k, rfl, rfl⟩

def pairDecodeFunction : ZFSet.{u} := onOmega naturalPairs (fun k => encodedPair (pairDecode k))

theorem pairDecodeFunction_value_iff (k : Nat) {p : ZFSet.{u}} :
    FunctionValue omegaTA naturalPairs pairDecodeFunction (natEncode k) p ↔
      p = encodedPair (pairDecode k) :=
  onOmega_value_iff (f := fun j => encodedPair (pairDecode j)) (fun _ => encodedPair_mem _) k

theorem pairDecodeFunction_surjective :
    SurjectiveTriple omegaTA naturalPairs pairDecodeFunction.{u} := by
  refine ⟨onOmega_isFunction (f := fun j => encodedPair (pairDecode j))
    (fun _ => encodedPair_mem _), ?_⟩
  intro p hp
  obtain ⟨ab, rfl⟩ := encodedPair_surjective hp
  obtain ⟨k, rfl⟩ := pairDecode_surjective ab
  exact ⟨_, natEncode_mem_omegaTA k, (pairDecodeFunction_value_iff k).mpr rfl⟩

theorem pairDecodeFunction_default {n : ZFSet.{u}} (hn : n ∈ omegaTA)
    (h : ¬ ∃ p, FunctionValue naturalPairs omegaTA pairCodeFunction p n) :
    FunctionValue omegaTA naturalPairs pairDecodeFunction n (encodedPair (0, 0)) := by
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  apply (pairDecodeFunction_value_iff k).mpr
  apply congrArg encodedPair
  symm
  apply pairDecode_default_of_not_code
  rintro ⟨a, b, rfl⟩
  exact h ⟨_, (pairCodeFunction_value_iff (a,b)).mpr rfl⟩

def integerEnumerationFunction : ZFSet.{u} := onOmega integersTA integerEnumeration

theorem integerEnumerationFunction_value_iff (k : Nat) {z : ZFSet.{u}} :
    FunctionValue omegaTA integersTA integerEnumerationFunction (natEncode k) z ↔
      z = integerEnumeration k :=
  onOmega_value_iff integerEnumeration_mem k

theorem integerEnumerationFunction_surjective :
    SurjectiveTriple omegaTA integersTA integerEnumerationFunction.{u} := by
  refine ⟨onOmega_isFunction integerEnumeration_mem, ?_⟩
  intro z hz
  obtain ⟨k, rfl⟩ := integerEnumeration_surjective hz
  exact ⟨_, natEncode_mem_omegaTA k, (integerEnumerationFunction_value_iff k).mpr rfl⟩

def safeIntegerEnumerationFunction : ZFSet.{u} := onOmega intNonzeroTA safeIntegerEnumeration

theorem safeIntegerEnumerationFunction_isFunction :
    IsFunctionTriple omegaTA intNonzeroTA safeIntegerEnumerationFunction.{u} :=
  onOmega_isFunction safeIntegerEnumeration_mem

theorem safeIntegerEnumerationFunction_value_iff (k : Nat) {z : ZFSet.{u}} :
    FunctionValue omegaTA intNonzeroTA safeIntegerEnumerationFunction (natEncode k) z ↔
      z = safeIntegerEnumeration k :=
  onOmega_value_iff safeIntegerEnumeration_mem k

theorem rationalEnumerationSequence_surjectiveTriple :
    SurjectiveTriple omegaTA rationalsTA rationalEnumerationSequence.{u} :=
  ⟨TA_PRO_00014_mem_functionSpace_iff.mp rationalEnumerationSequence_mem,
    fun _ hq => rationalEnumerationSequence_surjective hq⟩

/-- El denominador entero nulo se sustituye por el nombre (1, 0). -/
def rationalEnumerationCodes (k : Nat) : FractionCodes :=
  let num := pairDecode (pairDecode k).1
  let den := pairDecode (pairDecode k).2
  if h : den.1 = den.2 then ⟨num, (1, 0), by decide⟩ else ⟨num, den, h⟩

theorem rationalEnumerationCodes_spec :
    EvaluatesSequence rationalEnumerationCodes rationalEnumerationSequence.{u} := by
  intro k
  apply (rationalEnumerationSequence_value_iff k).mpr
  unfold rationalEnumerationCodes rationalEnumeration safeIntegerEnumeration
  dsimp only
  split <;> rfl

end TratadoAnalisis.Cauchy.Chapter10Enumeration
