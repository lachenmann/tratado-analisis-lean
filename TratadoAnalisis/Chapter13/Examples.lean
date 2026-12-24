import TratadoAnalisis.Chapter13.RealSequences

/-! Ejemplos de §§13.3, 13.10–13.12. Se conservan las hipótesis sobre el cuerpo
y los mismos predicados de convergencia y de punto límite. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.ArithmeticBridge AbstractCompleteness.NumeralArithmetic

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}
variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

/- Intercambiar el umbral y la precisión fuerza una cola constante. -/
include em in
theorem fixed_threshold_iff :
    (∃ N : Nat, ∀ ε : El F, 0 < ε → ∀ n, N ≤ n → mag (a n - x) < ε) ↔
      Agree a (constant x) := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    exact limit_unique em (tends_constant (a n))
      (show constant (a n) ⟶ᵣ x from fun ε e => Eventual.all fun _ => h ε e n hn)
  · rintro ⟨N, h⟩
    refine ⟨N, fun ε e n hn => ?_⟩
    have eq : a n = x := h n hn
    rwa [eq, sub_same, mag_of_nonneg le_rfl]

def alternating (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if n % 2 = 0 then 0 else 1

theorem alternating_values (F : OrderedFieldData.{u}) (n : Nat) :
    alternating F n = 0 ∨ alternating F n = 1 := by
  unfold alternating
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem alternating_between (F : OrderedFieldData.{u}) (n : Nat) :
    0 ≤ alternating F n ∧ alternating F n ≤ 1 := by
  rcases alternating_values F n with h | h
  · rw [h]
    exact ⟨le_rfl, (pos_one F).le⟩
  · rw [h]
    exact ⟨(pos_one F).le, le_rfl⟩

theorem alternating_bounded (F : OrderedFieldData.{u}) : Bounded (alternating F) :=
  ⟨⟨1, fun n => (alternating_between F n).2⟩, 0, fun n => (alternating_between F n).1⟩

theorem alternating_tails (N : Nat) :
    lower em C (alternating_bounded F).2 N = 0 ∧ upper C (alternating_bounded F).1 N = 1 := by
  have even : alternating F (2*N) = 0 := if_pos (by omega)
  have odd : alternating F (2*N+1) = 1 := if_neg (by omega)
  constructor
  · apply le_antisymm
    · exact le_trans (lower_le em C _ (show N ≤ 2*N by omega)) (le_of_eq even)
    · exact le_lower em C _ fun n _ => (alternating_between F n).1
  · apply le_antisymm
    · exact upper_le C _ fun n _ => (alternating_between F n).2
    · exact le_trans (le_of_eq odd.symm) (le_upper C _ (show N ≤ 2*N+1 by omega))

theorem alternating_extremes :
    limInf em C (alternating_bounded F) = 0 ∧ limSup em C (alternating_bounded F) = 1 := by
  have l := tends_lower em C (alternating_bounded F)
  have r := tends_upper em C (alternating_bounded F)
  have el : lower em C (alternating_bounded F).2 = constant 0 :=
    funext fun n => (alternating_tails em C n).1
  have er : upper C (alternating_bounded F).1 = constant 1 :=
    funext fun n => (alternating_tails em C n).2
  rw [el] at l
  rw [er] at r
  exact ⟨limit_unique em l (tends_constant 0), limit_unique em r (tends_constant 1)⟩

include em C in
theorem alternating_points :
    limitPoints (alternating F) = {F.z, F.o} ∧ ¬ Converges (alternating F) := by
  obtain ⟨l,r⟩ := alternating_extremes em C
  have zero := limInf_cluster em C (alternating_bounded F)
  have one := limSup_cluster em C (alternating_bounded F)
  rw [l] at zero
  rw [r] at one
  constructor
  · apply ZFSet.ext
    intro v
    rw [ZFSet.mem_pair]
    constructor
    · intro hv
      obtain ⟨x, rfl, φ, t⟩ := (ZFSet.mem_sep.mp hv).2
      rcases em (x = 0) with eq | ne
      · exact Or.inl (congrArg El.val eq)
      have h : Agree (extract (alternating F) φ) (constant 1) := by
        apply (t.nonzero ne).mono
        intro i hi
        obtain ⟨n, hn⟩ := φ.total i
        have k := extract_at (alternating F) hn
        exact k.trans ((alternating_values F n).resolve_left fun e => hi (k.trans e))
      exact Or.inr (congrArg El.val (limit_unique em (t.congr h) (tends_constant 1)))
    · rintro (rfl | rfl)
      · exact mem_limitPoints.mpr zero
      · exact mem_limitPoints.mpr one
  · intro h
    have e := (convergence_extremes em C (alternating_bounded F)).1.mp h
    exact (ne_of_lt (pos_one F)) (l.symm.trans (e.trans r))

def spike (c : El F) : RealSeq F := fun n => if n = 0 then c else 0

theorem spike_agree (c : El F) : Agree (spike c) (constant 0) :=
  ⟨1, fun _ hn => if_neg (Nat.ne_of_gt hn)⟩

theorem spike_zero (c : El F) : spike c ⟶ᵣ 0 :=
  (tends_constant _).congr (spike_agree c).symm

theorem spike_extremes (c : El F) (hc : 0 ≤ c) :
    let b := (spike_zero c).bounded
    upper C b.1 0 = c ∧ (∀ n, 1 ≤ n → lower em C b.2 n = 0 ∧ upper C b.1 n = 0) ∧
    limInf em C b = 0 ∧ limSup em C b = 0 := by
  let b := (spike_zero c).bounded
  refine ⟨le_antisymm (upper_le C _ ?_) (le_upper C b.1 (Nat.le_refl 0)),
    fun n hn => ?_, extreme_values em C b (spike_zero c)⟩
  · intro n _
    unfold spike
    split
    · exact le_rfl
    · exact hc
  · have h (m : Nat) (hm : n ≤ m) : spike c m = 0 :=
      if_neg (Nat.ne_of_gt (le_trans hn hm))
    exact ⟨le_antisymm (le_trans (lower_le em C b.2 le_rfl) (le_of_eq (h n le_rfl)))
      (le_lower em C b.2 fun i t => le_of_eq (h i t).symm),
      le_antisymm (upper_le C b.1 fun i t => le_of_eq (h i t))
        (le_trans (le_of_eq (h n le_rfl).symm) (le_upper C b.1 le_rfl))⟩

include em C in
theorem numerals_no_cluster : limitPoints (num F) = ∅ := by
  apply ZFSet.ext
  intro v
  refine ⟨fun h => ?_, fun h => (ZFSet.notMem_empty _ h).elim⟩
  obtain ⟨x, rfl, hx⟩ := (ZFSet.mem_sep.mp h).2
  obtain ⟨i, hi, t, ht, lt⟩ := complete_arch em C (x + 1).val (x + 1).mem
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hi
  rw [numeral_unique F.laws hi ht (num_spec F N)] at lt
  obtain ⟨n, hn, k⟩ := hx.visits 1 (pos_one F) N
  exact (not_lt_of_ge (le_trans (show x + 1 < num F N from lt).le
    ((num_le F _ _).mp hn)) ((error_lt _ _ _).mp k).2).elim

end

end TratadoAnalisis.Chapter13
