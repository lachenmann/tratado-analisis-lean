import TratadoAnalisis.Naturals.OrderedArithmetic

/-!
# Correspondencias de orden del capítulo 1

La comparación usa el orden aritmético y los naturales de von Neumann ya
construidos. La inclusión propia se escribe como inclusión y desigualdad.
-/

namespace TratadoAnalisis.Naturals.Chapter01Order

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.OrderedArithmetic
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.AbstractCompleteness.Manual0008

/-- §1.6.9: el orden aritmético coincide con la inclusión conjuntista. -/
theorem natLETA_iff_subset {m n : ZFSet.{u}}
    (hm : m ∈ omegaTA) (hn : n ∈ omegaTA) :
    NatLETA m n ↔ m ⊆ n := by
  rcases (TA_PRO_00170_nat_trichotomy hm hn).1 with hlt | heq | hgt
  · have hmem := (TA_THM_00021_strict_iff_mem hm hn).mp hlt
    exact ⟨fun _ => (TA_PRO_00021_transitive_irreflexive hn).1 m hmem,
      fun _ => hlt.1⟩
  · subst n
    constructor
    · intro _ x hx
      exact hx
    · intro _
      exact TA_THM_00020_nat_total_order.1 m hm
  · have hmem := (TA_THM_00021_strict_iff_mem hn hm).mp hgt
    constructor
    · intro hle
      exact (hgt.2 (TA_THM_00020_nat_total_order.2.1 n m hn hm hgt.1 hle)).elim
    · intro hsub
      exact ((TA_PRO_00021_transitive_irreflexive hn).2 (hsub hmem)).elim

/-- §1.6.10: el orden estricto coincide con la inclusión propia. -/
theorem natStrict_iff_proper_subset {m n : ZFSet.{u}}
    (hm : m ∈ omegaTA) (hn : n ∈ omegaTA) :
    StrictFromLeManual NatLETA m n ↔ m ⊆ n ∧ m ≠ n := by
  constructor
  · intro hlt
    exact ⟨(natLETA_iff_subset hm hn).mp hlt.1, hlt.2⟩
  · rintro ⟨hsub, hne⟩
    exact ⟨(natLETA_iff_subset hm hn).mpr hsub, hne⟩

/-- §1.6.11: un natural pertenece a su suma con un sucesor. -/
theorem mem_add_succ {m k n : ZFSet.{u}}
    (hm : m ∈ omegaTA) (hk : k ∈ omegaTA)
    (hadd : NatAddRel m (succ k) n) : m ∈ n := by
  obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm
  obtain ⟨K, rfl⟩ := exists_natEncode_eq_of_mem hk
  rw [← natEncode_succ K] at hadd
  rw [natAddGraph_natEncode_value_iff.mp hadd]
  exact (natEncode_mem_natEncode_iff M (M + (K + 1))).mpr (by omega)

/-- §1.6.15: inducción fuerte derivada de la inducción ordinaria. -/
theorem natStrongInduction (P : ZFSet.{u} → Prop)
    (step : ∀ n : ZFSet.{u}, n ∈ omegaTA →
      (∀ m : ZFSet.{u}, m ∈ omegaTA → StrictFromLeManual NatLETA m n → P m) → P n) :
    ∀ n : ZFSet.{u}, n ∈ omegaTA → P n := by
  have hsmaller : ∀ n : ZFSet.{u}, n ∈ omegaTA →
      ∀ m : ZFSet.{u}, m ∈ omegaTA → StrictFromLeManual NatLETA m n → P m := by
    apply TA_THM_00008_induction
    · intro m hm hlt
      exact (ZFSet.notMem_empty m
        ((TA_THM_00021_strict_iff_mem hm omegaTA_isInductive.1).mp hlt)).elim
    · intro n hn ih m hm hlt
      have hmem := (TA_THM_00021_strict_iff_mem hm (TA_PRO_00022_succ_closed hn)).mp hlt
      rcases ZFSet.mem_insert_iff.mp hmem with heq | hmem
      · subst m
        exact step n hn ih
      · exact ih m hm ((TA_THM_00021_strict_iff_mem hm hn).mpr hmem)
  intro n hn
  exact step n hn (hsmaller n hn)

end TratadoAnalisis.Naturals.Chapter01Order
