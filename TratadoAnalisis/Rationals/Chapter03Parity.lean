import TratadoAnalisis.Rationals.IrrationalitySqrtTwo

namespace TratadoAnalisis.Rationals.Chapter03Parity
universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Rationals.IrrationalityPrep
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo

/-- §3.9.2: el testigo de paridad es un natural conjuntista. -/
theorem evenOmegaTA_iff_graph {n : ZFSet.{u}} :
    EvenOmegaTA n ↔ ∃ k ∈ omegaTA,
      ZFSet.pair (ZFSet.pair natTwoTA k) n ∈ natMulGraph := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨natEncode k, natEncode_mem_omegaTA k, natMulGraph_natEncode 2 k⟩
  · rintro ⟨k, hk, hn⟩
    obtain ⟨K, rfl⟩ := exists_natEncode_eq_of_mem hk
    exact ⟨K, natMulGraph_natEncode_value_iff.mp hn⟩

/-- §3.9.2: formar el sucesor del producto da la fórmula para los impares. -/
theorem oddOmegaTA_iff_graph {n : ZFSet.{u}} :
    OddOmegaTA n ↔ ∃ k ∈ omegaTA, ∃ d : ZFSet.{u},
      ZFSet.pair (ZFSet.pair natTwoTA k) d ∈ natMulGraph ∧
      ZFSet.pair (ZFSet.pair d (succ ∅)) n ∈ natAddGraph := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨natEncode k, natEncode_mem_omegaTA k, natEncode (2 * k),
      natMulGraph_natEncode 2 k, natAddGraph_natEncode (2 * k) 1⟩
  · rintro ⟨k, hk, d, hd, hn⟩
    obtain ⟨K, rfl⟩ := exists_natEncode_eq_of_mem hk
    have he : d = natEncode (2 * K) := natMulGraph_natEncode_value_iff.mp hd
    subst d
    exact ⟨K, natAddGraph_natEncode_value_iff.mp hn⟩

/-- §3.9.3: la dicotomía exclusiva se cumple en toda la copia conjuntista. -/
theorem omegaTA_parity_dichotomy {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    (EvenOmegaTA n ∨ OddOmegaTA n) ∧ ¬ (EvenOmegaTA n ∧ OddOmegaTA n) := by
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  rw [evenOmegaTA_natEncode_iff, oddOmegaTA_natEncode_iff]
  exact TA_LEM_00016_parity_dichotomy N

/-- §3.9.4: el cuadrado es el valor del producto natural conjuntista. -/
theorem omegaTA_even_square_implies_even {n d : ZFSet.{u}} (hn : n ∈ omegaTA)
    (hd : ZFSet.pair (ZFSet.pair n n) d ∈ natMulGraph)
    (he : EvenOmegaTA d) : EvenOmegaTA n := by
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  have heq := natMulGraph_natEncode_value_iff.mp hd
  subst d
  exact (evenOmegaTA_natEncode_iff N).mpr
    (TA_LEM_00017_even_square_implies_even ((evenOmegaTA_natEncode_iff (N * N)).mp he))

/-- §3.9.1: el dos natural es el sucesor de uno. -/
theorem natTwoTA_eq_succ_one : (natTwoTA : ZFSet.{u}) = succ (succ ∅) := rfl

/-- §3.9.1: el dos natural es el valor de la suma de uno consigo mismo. -/
theorem natTwoTA_add_one_one :
    ZFSet.pair (ZFSet.pair (succ (∅ : ZFSet.{u})) (succ ∅)) natTwoTA ∈ natAddGraph :=
  natAddGraph_natEncode 1 1

end TratadoAnalisis.Rationals.Chapter03Parity
