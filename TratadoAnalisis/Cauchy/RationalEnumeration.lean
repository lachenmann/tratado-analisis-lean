import TratadoAnalisis.Rationals.Algebra
import Mathlib.Data.List.ProdSigma
import TratadoAnalisis.Cauchy.RationalSequences
import TratadoAnalisis.Foundations.RelationalFunctions

/-!
# Enumeración racional canónica (§10.2.1–§10.2.6)

El decodificador busca en un cuadrado finito que contiene todo par de código n.
La enumeración usa las clases enteras de los pares decodificados.
-/

namespace TratadoAnalisis.Cauchy
universe u
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Integers.Construction Integers.Operations Integers.Multiplication Integers.Algebra
open Rationals.IntegerPrep Rationals.Construction Rationals.Additive Rationals.Algebra
open Foundations.RelationalFunctions RationalSequences

/-- Código cuadrático de un par de naturales (§10.2.1). -/
def pairCode (a b : Nat) : Nat := (a + b) * (a + b) + a

private theorem pairCode_lt_of_sum_lt {a b c d : Nat} (h : a + b < c + d) :
    pairCode a b < pairCode c d := by
  have hsq := Nat.mul_self_le_mul_self (show a + b+1 ≤ c + d by omega)
  have hgap : (a + b) * (a + b) + a < (a + b+1) * (a + b+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  unfold pairCode
  omega

theorem pairCode_injective : Function.Injective (fun p : Nat × Nat => pairCode p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change pairCode a b = pairCode c d at h
  have hsum : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · have hbad := pairCode_lt_of_sum_lt hlt
      omega
    · exact heq
    · have hbad := pairCode_lt_of_sum_lt hgt
      omega
  have ha : a = c := by
    change pairCode a b = pairCode c d at h
    unfold pairCode at h
    rw [hsum] at h
    omega
  have hb : b = d := by omega
  exact Prod.ext ha hb

private def pairCandidates (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).product (List.range (n + 1))

/-- Inversa sobre la imagen del código, con (0, 0) como valor por defecto. -/
def pairDecode (n : Nat) : Nat × Nat :=
  ((pairCandidates n).find? (fun p => decide (pairCode p.1 p.2 = n))).getD (0, 0)

@[simp] theorem pairDecode_pairCode (a b : Nat) : pairDecode (pairCode a b) = (a, b) := by
  have hsq : a + b ≤ (a + b) * (a + b) := Nat.le_mul_self _
  have hmem : (a, b) ∈ pairCandidates (pairCode a b) := by
    apply List.mem_product.mpr
    constructor <;> apply List.mem_range.mpr <;> unfold pairCode <;> omega
  unfold pairDecode
  cases hfind : (pairCandidates (pairCode a b)).find?
      (fun p => decide (pairCode p.1 p.2 = pairCode a b)) with
  | none =>
      have hnot := List.find?_eq_none.mp hfind (a, b) hmem
      exact (hnot (by simp only [decide_true])).elim
  | some p =>
      have hpCode : pairCode p.1 p.2 = pairCode a b := of_decide_eq_true
        (List.find?_some (p := fun t : Nat × Nat => decide (pairCode t.1 t.2 = pairCode a b)) hfind)
      have hp : p = (a, b) := pairCode_injective hpCode
      simp only [Option.getD_some, hp]

theorem pairDecode_default_of_not_code {n : Nat}
    (hn : ¬ ∃ a b : Nat, pairCode a b = n) : pairDecode n = (0, 0) := by
  unfold pairDecode
  cases hfind : (pairCandidates n).find? (fun p => decide (pairCode p.1 p.2 = n)) with
  | none => rfl
  | some p => exact (hn ⟨p.1, p.2, of_decide_eq_true
      (List.find?_some (p := fun t : Nat × Nat => decide (pairCode t.1 t.2 = n)) hfind)⟩).elim

theorem pairDecode_surjective : Function.Surjective pairDecode := by
  rintro ⟨a, b⟩
  exact ⟨pairCode a b, pairDecode_pairCode a b⟩

def integerEnumeration (n : Nat) : ZFSet.{u} :=
  intClass (ZFSet.pair (natEncode (pairDecode n).1) (natEncode (pairDecode n).2))

theorem integerEnumeration_mem (n : Nat) : integerEnumeration.{u} n ∈ integersTA :=
  intClass_mem_integersTA (mem_intDomain_iff.mpr
    ⟨natEncode (pairDecode n).1, natEncode (pairDecode n).2,
      natEncode_mem_omegaTA _, natEncode_mem_omegaTA _, rfl⟩)

theorem integerEnumeration_surjective {z : ZFSet.{u}} (hz : z ∈ integersTA) :
    ∃ n : Nat, integerEnumeration n = z := by
  obtain ⟨a, b,h⟩ := exists_natEncode_intClass_of_mem hz
  refine ⟨pairCode a b, ?_⟩
  simpa only [integerEnumeration, pairDecode_pairCode] using h.symm

theorem integerEnumeration_eq_zero_iff (n : Nat) :
    integerEnumeration.{u} n = intZero ↔ (pairDecode n).1 = (pairDecode n).2 := by
  simpa only [integerEnumeration, intZero, Nat.add_zero, Nat.zero_add] using
    (TA_PRO_00038_natEncode_class_eq_iff (pairDecode n).1 (pairDecode n).2 0 0)

def safeIntegerEnumeration (n : Nat) : ZFSet.{u} :=
  if (pairDecode n).1 = (pairDecode n).2 then intOne else integerEnumeration n

theorem safeIntegerEnumeration_mem (n : Nat) : safeIntegerEnumeration.{u} n ∈ intNonzeroTA := by
  unfold safeIntegerEnumeration
  split
  · exact intOne_mem_intNonzeroTA
  · next h =>
      exact mem_intNonzeroTA_iff.mpr ⟨integerEnumeration_mem n,
        fun hz => h ((integerEnumeration_eq_zero_iff n).mp hz)⟩

theorem safeIntegerEnumeration_eq_of_nonzero (n : Nat)
    (hn : integerEnumeration.{u} n ≠ intZero) :
    safeIntegerEnumeration n = integerEnumeration.{u} n := by
  unfold safeIntegerEnumeration
  split
  · next h => exact (hn ((integerEnumeration_eq_zero_iff n).mpr h)).elim
  · rfl

theorem safeIntegerEnumeration_eq_of_zero (n : Nat)
    (hn : integerEnumeration.{u} n = intZero) : safeIntegerEnumeration.{u} n = intOne := by
  simp only [safeIntegerEnumeration, (integerEnumeration_eq_zero_iff n).mp hn, ↓reduceIte]

/-- Clase racional formada con el numerador entero y el denominador seguro. -/
def rationalEnumeration (n : Nat) : ZFSet.{u} :=
  ratClass (ZFSet.pair (integerEnumeration (pairDecode n).1)
    (safeIntegerEnumeration (pairDecode n).2))

theorem rationalEnumeration_mem (n : Nat) : rationalEnumeration.{u} n ∈ rationalsTA :=
  ratClass_mem_rationalsTA (mem_ratDomain_iff.mpr
    ⟨integerEnumeration (pairDecode n).1, safeIntegerEnumeration (pairDecode n).2,
      integerEnumeration_mem _, safeIntegerEnumeration_mem _, rfl⟩)

theorem rationalEnumeration_surjective {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    ∃ n : Nat, rationalEnumeration n = q := by
  obtain ⟨a, b,ha,hb,hq⟩ := exists_ratClass_pair_of_mem hq
  obtain ⟨i,hi⟩ := integerEnumeration_surjective ha
  obtain ⟨j,hj⟩ := integerEnumeration_surjective (mem_intNonzeroTA_iff.mp hb).1
  have hj0 : integerEnumeration.{u} j ≠ intZero := by
    rw [hj]
    exact (mem_intNonzeroTA_iff.mp hb).2
  refine ⟨pairCode i j, ?_⟩
  simp only [rationalEnumeration, pairDecode_pairCode,
    safeIntegerEnumeration_eq_of_nonzero j hj0, hi, hj]
  exact hq.symm

/-- Triple conjuntista de la enumeración canónica de los racionales. -/
def rationalEnumerationSequence : ZFSet.{u} :=
  functionOfRelation omegaTA rationalsTA (fun N q =>
    ∃ k : Nat, N = natEncode k ∧ q = rationalEnumeration k)

theorem rationalEnumerationSequence_mem :
    (rationalEnumerationSequence : ZFSet.{u}) ∈ rationalSequences := by
  apply functionOfRelation_mem
  intro N hN
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hN
  refine ⟨rationalEnumeration k, ⟨rationalEnumeration_mem k, k, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, l, hkl, rfl⟩
  rw [natEncode_injective hkl]

theorem rationalEnumerationSequence_value_iff (k : Nat) {q : ZFSet.{u}} :
    SequenceValue rationalEnumerationSequence (natEncode k) q ↔ q = rationalEnumeration k := by
  constructor
  · intro h
    obtain ⟨_, _, l, hkl, rfl⟩ := functionOfRelation_value_iff.mp h
    rw [natEncode_injective hkl]
  · rintro rfl
    exact functionOfRelation_value_iff.mpr
      ⟨natEncode_mem_omegaTA k, rationalEnumeration_mem k, k, rfl, rfl⟩

theorem rationalEnumerationSequence_surjective {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ SequenceValue rationalEnumerationSequence N q := by
  obtain ⟨k, hk⟩ := rationalEnumeration_surjective hq
  exact ⟨natEncode k, natEncode_mem_omegaTA k, (rationalEnumerationSequence_value_iff k).mpr hk.symm⟩

end TratadoAnalisis.Cauchy
