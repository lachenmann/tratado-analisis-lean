import TratadoAnalisis.Chapter13.Arithmetic
import TratadoAnalisis.Abstract.InfimumManual0008

/-! §§13.4, 13.7, 13.8.4 y 13.12.3. Extremos de las imágenes de segmentos
finales. El índice cero recupera el recorrido completo. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition
open AbstractCompleteness.Manual0008

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def tailSet (a : RealSeq F) (N : Nat) :=
  functionImage omegaTA F.S (graph a) (segment N)

theorem mem_tailSet {v : ZFSet.{u}} {N : Nat} :
    v ∈ tailSet a N ↔ ∃ n, N ≤ n ∧ v = (a n).val := by
  constructor
  · intro h
    obtain ⟨_, i, hi, t⟩ := mem_functionImage_iff.mp h
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem (ZFSet.mem_sep.mp hi).1
    exact ⟨n, (mem_segment _ _).mp hi,
      functionValue_unique (graph_mem a) (natEncode_mem_omegaTA n) t (term _ _)⟩
  · rintro ⟨n, hn, rfl⟩
    exact mem_functionImage_iff.mpr
      ⟨(a n).mem, _, (mem_segment n _).mpr hn, term a n⟩

theorem range_eq (a : RealSeq F) : functionImage omegaTA F.S (graph a) omegaTA = tailSet a 0 := by
  have h : omegaTA.{u} = segment 0 := by
    apply ZFSet.ext
    intro i
    refine ⟨fun k => ?_, fun k => (ZFSet.mem_sep.mp k).1⟩
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem k
    exact (mem_segment _ _).mpr (Nat.zero_le n)
  exact congrArg (functionImage omegaTA F.S (graph a)) h

theorem tailSet_subset (a : RealSeq F) (N : Nat) : tailSet a N ⊆ F.S :=
  fun _ h => (mem_functionImage_iff.mp h).1

theorem tailSet_nonempty (a : RealSeq F) (N : Nat) : tailSet a N ≠ ∅ := by
  have h : (a N).val ∈ tailSet a N := mem_tailSet.mpr ⟨N, le_rfl, rfl⟩
  intro e
  exact ZFSet.notMem_empty _ (e ▸ h)

theorem tailSet_mono (a : RealSeq F) {N M : Nat} (h : N ≤ M) :
    tailSet a M ⊆ tailSet a N := by
  intro i hi
  obtain ⟨n, k, e⟩ := mem_tailSet.mp hi
  exact mem_tailSet.mpr ⟨n, le_trans h k, e⟩

theorem upper_tail {N : Nat} : IsUpperBound F.S (tailSet a N) F.ord x.val ↔
    ∀ n, N ≤ n → a n ≤ x := by
  refine ⟨fun h n hn => h.2 _ (mem_tailSet.mpr ⟨n, hn, rfl⟩), fun h => ⟨x.mem, ?_⟩⟩
  intro v hv
  obtain ⟨n, k, rfl⟩ := mem_tailSet.mp hv
  exact h n k

theorem lower_tail {N : Nat} : IsLowerBound F.S (tailSet a N) F.ord x.val ↔
    ∀ n, N ≤ n → x ≤ a n := by
  refine ⟨fun h n hn => h.2 _ (mem_tailSet.mpr ⟨n, hn, rfl⟩), fun h => ⟨x.mem, ?_⟩⟩
  intro v hv
  obtain ⟨n, k, rfl⟩ := mem_tailSet.mp hv
  exact h n k

theorem upperBounded_iff : UpperBounded a ↔
    ∃ v, IsUpperBound F.S (functionImage omegaTA F.S (graph a) omegaTA) F.ord v := by
  rw [range_eq]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.val, upper_tail.mpr fun n _ => h n⟩
  · rintro ⟨v, h⟩
    exact ⟨⟨v, h.1⟩, fun n => (upper_tail (x := ⟨v, h.1⟩)).mp h n (Nat.zero_le _)⟩

theorem lowerBounded_iff : LowerBounded a ↔
    ∃ v, IsLowerBound F.S (functionImage omegaTA F.S (graph a) omegaTA) F.ord v := by
  rw [range_eq]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.val, lower_tail.mpr fun n _ => h n⟩
  · rintro ⟨v, h⟩
    exact ⟨⟨v, h.1⟩, fun n => (lower_tail (x := ⟨v, h.1⟩)).mp h n (Nat.zero_le _)⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include C in
theorem sup_rule (hu : UpperBounded a) (N : Nat) :
    ∃! s, s ∈ F.S ∧ IsSupremum F.S (tailSet a N) F.ord s := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨s, hs⟩ := C.2 _ (tailSet_subset a N) (tailSet_nonempty a N)
    ⟨b.val, upper_tail.mpr fun n _ => hb n⟩
  exact ⟨s, ⟨hs.1.1, hs⟩, fun t ht =>
    F.laws.2.1.2.1 _ _ ht.1 hs.1.1 (ht.2.2 _ hs.1) (hs.2 _ ht.2.1)⟩

include em C in
theorem inf_rule (hl : LowerBounded a) (N : Nat) :
    ∃! s, s ∈ F.S ∧ IsInfimum F.S (tailSet a N) F.ord s := by
  obtain ⟨b, hb⟩ := hl
  obtain ⟨s, hs⟩ := TA_PRO_00076_infimum_from_supremum_manual em _ _ _ _ _ _ _ C
    (tailSet_subset a N) (tailSet_nonempty a N) ⟨b.val, lower_tail.mpr fun n _ => hb n⟩
  exact ⟨s, ⟨hs.1.1, hs⟩, fun t ht =>
    F.laws.2.1.2.1 _ _ ht.1 hs.1.1 (hs.2 _ ht.2.1) (ht.2.2 _ hs.1)⟩

def upper (hu : UpperBounded a) : RealSeq F := fun N => out F _ (sup_rule C hu N)
def lower (hl : LowerBounded a) : RealSeq F := fun N => out F _ (inf_rule em C hl N)

theorem upper_spec (hu : UpperBounded a) (N : Nat) :
    IsSupremum F.S (tailSet a N) F.ord (upper C hu N).val :=
  (output_spec (sup_rule C hu N)).2

theorem lower_spec (hl : LowerBounded a) (N : Nat) :
    IsInfimum F.S (tailSet a N) F.ord (lower em C hl N).val :=
  (output_spec (inf_rule em C hl N)).2

theorem le_upper (hu : UpperBounded a) {N n : Nat} (h : N ≤ n) : a n ≤ upper C hu N :=
  upper_tail.mp (upper_spec C hu N).1 n h

theorem lower_le (hl : LowerBounded a) {N n : Nat} (h : N ≤ n) : lower em C hl N ≤ a n :=
  lower_tail.mp (lower_spec em C hl N).1 n h

theorem upper_le (hu : UpperBounded a) {N : Nat} (h : ∀ n, N ≤ n → a n ≤ x) :
    upper C hu N ≤ x :=
  (upper_spec C hu N).2 _ (upper_tail.mpr h)

theorem le_lower (hl : LowerBounded a) {N : Nat} (h : ∀ n, N ≤ n → x ≤ a n) :
    x ≤ lower em C hl N :=
  (lower_spec em C hl N).2 _ (lower_tail.mpr h)

include em in
theorem approach_upper (hu : UpperBounded a) {N : Nat} (h : x < upper C hu N) :
    ∃ n, N ≤ n ∧ x < a n := by
  rcases em (∃ n, N ≤ n ∧ x < a n) with t | t
  · exact t
  exact (not_lt_of_ge (upper_le C hu (N := N) fun n k =>
    le_of_no_lt em fun l => t ⟨n, k, l⟩) h).elim

theorem approach_lower (hl : LowerBounded a) {N : Nat} (h : lower em C hl N < x) :
    ∃ n, N ≤ n ∧ a n < x := by
  rcases em (∃ n, N ≤ n ∧ a n < x) with t | t
  · exact t
  exact (not_lt_of_ge (le_lower em C hl (N := N) fun n k =>
    le_of_no_lt em fun l => t ⟨n, k, l⟩) h).elim

end

end TratadoAnalisis.Chapter13
