import TratadoAnalisis.Chapter14.Leibniz

/-! §14.11.4–7. Signo del resto, cota del primer término omitido y ejemplos. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem enclose_sum (p : Nonneg b) (h : Falling b) (s : SumsTo (alternate b) x) (k : Nat) :
    oddSums b k ≤ x ∧ x ≤ evenSums b k := by
  obtain ⟨y, t, v⟩ := leibniz em C p h ((leibniz_iff em C p h).mp ⟨x,s⟩)
  exact (limit_unique em t s) ▸ v k

include em C in
theorem consecutive_bounds (p : Nonneg b) (h : Falling b) (s : SumsTo (alternate b) x)
    (k : Nat) :
    (sums (alternate b) (2*k+1) ≤ x ∧ x ≤ sums (alternate b) (2*k)) ∧
    (sums (alternate b) (2*k+1) ≤ x ∧ x ≤ sums (alternate b) (2*k+2)) := by
  have t := enclose_sum em C p h s k
  have r := (enclose_sum em C p h s (k+1)).2
  rw [evenSums, show 2*(k+1) = 2*k+2 by omega] at r
  exact ⟨t, t.1, r⟩

include em C in
theorem leibniz_remainder (p : Nonneg b) (h : Falling b) (s : SumsTo (alternate b) x)
    (n : Nat) :
    let u := sums (alternate b) n
    0 ≤ powers (-1) n * (u-x) ∧ powers (-1) n * (u-x) ≤ b (n+1) ∧
      mag (x-u) ≤ b (n+1) := by
  have even (k : Nat) : 0 ≤ evenSums b k - x ∧ evenSums b k - x ≤ b (2*k+1) := by
    obtain ⟨v,w⟩ := enclose_sum em C p h s k
    refine ⟨(sub_nonneg_iff _ _).mpr w, ?_⟩
    rw [← even_gap b k, minus_le, plus_comm _ (oddSums _ _), plus_comm _ x, translate]
    exact v
  have odd (k : Nat) : 0 ≤ x - oddSums b k ∧ x - oddSums b k ≤ b (2*k+2) := by
    refine ⟨(sub_nonneg_iff _ _).mpr (enclose_sum em C p h s k).1, ?_⟩
    rw [sub_le_iff, plus_comm, ← even_eq]
    exact (enclose_sum em C p h s (k+1)).2
  dsimp only
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  · rw [sign_even, one_times]
    refine ⟨(even k).1, (even k).2, ?_⟩
    change mag (x - evenSums b k) ≤ _
    rw [← opp_diff, mag_neg, mag_of_nonneg (even k).1]
    exact (even k).2
  · rw [sign_odd, neg_times, one_times, opp_diff]
    refine ⟨(odd k).1, (odd k).2, ?_⟩
    change mag (x - oddSums b k) ≤ _
    rw [mag_of_nonneg (odd k).1]
    exact (odd k).2

include em C in
theorem alternating_harmonic : Conditional (alternate (radius F)) := by
  have p : Nonneg (radius F) := fun n => (radius_pos F n).le
  refine ⟨(leibniz_iff em C p (radius_falling F)).mpr (radius_zero em C), ?_⟩
  rw [Absolute, alternate_mag p]
  exact harmonic_diverges F

def gaps (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if n%2 = 0 then radius F (n/2) else 0

theorem gaps_even (F : OrderedFieldData.{u}) (n : Nat) : gaps F (2*n) = radius F n := by
  rw [gaps, if_pos (by omega), show 2*n/2 = n by omega]

theorem gaps_odd (F : OrderedFieldData.{u}) (n : Nat) : gaps F (2*n+1) = 0 := by
  rw [gaps, if_neg (by omega)]

theorem gaps_diverge (F : OrderedFieldData.{u}) : Diverges (alternate (gaps F)) := by
  rintro ⟨x, t⟩
  have e : (fun n => alternate (gaps F) (2*n) + alternate (gaps F) (2*n+1)) =
      radius F := by
    funext n
    rw [alternate_even, alternate_odd, gaps_even, gaps_odd]
    exact minus_zero _
  have eq : (fun k => sums (alternate (gaps F)) (2*k+1)) = sums (radius F) := by
    funext k
    rw [pair_sum, e]
  have l := reindex (f := fun k => 2*k+1) t (fun k => by omega)
  rw [eq] at l
  exact harmonic_diverges F ⟨x,l⟩

include em C in
theorem gaps_example : Nonneg (gaps F) ∧ gaps F ⟶ᵣ 0 ∧ ¬ Falling (gaps F) ∧
    Diverges (alternate (gaps F)) := by
  have p : Nonneg (gaps F) := by
    intro n
    unfold gaps
    split
    · exact (radius_pos F _).le
    · exact le_rfl
  have t : gaps F ⟶ᵣ 0 := interlace
    ((radius_zero em C).congr (Eventual.all fun n => (gaps_even F n).symm))
    ((tends_constant _).congr (Eventual.all fun n => (gaps_odd F n).symm))
  exact ⟨p, t, fun l => gaps_diverge F ((leibniz_iff em C p l).mpr t), gaps_diverge F⟩

end

end TratadoAnalisis.Chapter14
