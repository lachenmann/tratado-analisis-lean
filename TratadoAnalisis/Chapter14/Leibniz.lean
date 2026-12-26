import TratadoAnalisis.Chapter14.Absolute
import TratadoAnalisis.Chapter14.Geometric

/-! §14.11.1–3, 5. Dos sucesiones monótonas y la distancia entre sus términos. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def alternate (b : RealSeq F) : RealSeq F := fun n => powers (-1) n * b n

theorem sign_even (F : OrderedFieldData.{u}) (k : Nat) :
    powers (-1 : El F) (2*k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, power_step, power_step, ih,
      one_times, neg_times, one_times, neg_neg_el]

theorem sign_odd (F : OrderedFieldData.{u}) (k : Nat) :
    powers (-1 : El F) (2*k+1) = -1 := by rw [power_step, sign_even, one_times]

theorem alternate_even (b : RealSeq F) (k : Nat) : alternate b (2*k) = b (2*k) := by
  rw [alternate, sign_even, one_times]

theorem alternate_odd (b : RealSeq F) (k : Nat) : alternate b (2*k+1) = -b (2*k+1) := by
  rw [alternate, sign_odd, neg_times, one_times]

theorem alternate_mag (h : Nonneg b) : magnitudes (alternate b) = b := by
  funext n
  change mag (powers (-1) n * b n) = b n
  rw [mag_mul, power_mag, mag_neg, mag_one, power_one, one_times, mag_of_nonneg (h n)]

def evenSums (b : RealSeq F) : RealSeq F := fun k => sums (alternate b) (2*k)
def oddSums (b : RealSeq F) : RealSeq F := fun k => sums (alternate b) (2*k+1)

theorem odd_eq (b : RealSeq F) (k : Nat) :
    oddSums b k = evenSums b k - b (2*k+1) := by
  rw [oddSums, sums_step, alternate_odd]
  rfl

theorem even_eq (b : RealSeq F) (k : Nat) :
    evenSums b (k+1) = oddSums b k + b (2*k+2) := by
  rw [evenSums, show 2*(k+1) = 2*k+2 by omega, sums_step,
    show 2*k+2 = 2*(k+1) by omega, alternate_even, show 2*(k+1) = 2*k+2 by omega]
  rfl

theorem even_gap (b : RealSeq F) (k : Nat) :
    evenSums b k - oddSums b k = b (2*k+1) := by
  apply plus_cancel (z := oddSums b k)
  rw [minus_plus, plus_comm, odd_eq, minus_plus]

theorem even_falling (h : Falling b) : Falling (evenSums b) := by
  apply falling_steps
  intro k
  rw [even_eq]
  have u := add_le_add_el (le_refl (oddSums b k)) (h (show 2*k+1 ≤ 2*k+2 by omega))
  rwa [odd_eq, minus_plus, ← odd_eq] at u

theorem odd_rising (h : Falling b) : Rising (oddSums b) := by
  apply rising_steps
  intro k
  rw [odd_eq b (k+1), even_eq, ← translate _ _ (b (2*(k+1)+1)), minus_plus]
  exact add_le_add_el le_rfl (h (by omega))

theorem parity_bounds (p : Nonneg b) (h : Falling b) (k : Nat) :
    oddSums b k ≤ evenSums b (k+1) ∧ evenSums b (k+1) ≤ evenSums b k ∧
    oddSums b k ≤ oddSums b (k+1) :=
  ⟨by rw [even_eq]; exact add_bound _ (p _), even_falling h (Nat.le_succ k),
    odd_rising h (Nat.le_succ k)⟩

theorem odd_le_even (p : Nonneg b) (h : Falling b) (i j : Nat) :
    oddSums b i ≤ evenSums b j := by
  have t := (parity_bounds p h (i+j)).1
  exact le_trans (odd_rising h (Nat.le_add_right i j)) (le_trans t (even_falling h (by omega)))

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C in
theorem parity_limits (p : Nonneg b) (h : Falling b) :
    Converges (oddSums b) ∧ Converges (evenSums b) :=
  ⟨⟨_, rising_limit em C (odd_rising h) ⟨_, fun i => odd_le_even p h i 0⟩⟩,
    ⟨_, falling_limit em C (even_falling h) ⟨_, fun i => odd_le_even p h 0 i⟩⟩⟩

include em in
theorem parity_limit_order (h : Falling b) (s : oddSums b ⟶ᵣ x) (t : evenSums b ⟶ᵣ y)
    (k : Nat) : oddSums b k ≤ x ∧ y ≤ evenSums b k :=
  ⟨limit_order em (tends_constant _) s ⟨k, fun _ hi => odd_rising h hi⟩,
    limit_order em t (tends_constant _) ⟨k, fun _ hi => even_falling h hi⟩⟩

include em C in
theorem leibniz (p : Nonneg b) (h : Falling b) (t : b ⟶ᵣ 0) :
    ∃ s, SumsTo (alternate b) s ∧ ∀ k, oddSums b k ≤ s ∧ s ≤ evenSums b k := by
  have u : UpperBounded (oddSums b) := ⟨_, fun i => odd_le_even p h i 0⟩
  have k := rising_limit em C (odd_rising h) u
  refine ⟨upper C u 0, interlace ?_ k, fun i => ⟨le_upper C u (Nat.zero_le i),
    upper_le C u (fun j _ => odd_le_even p h j i)⟩⟩
  have v := k.add (reindex (f := fun i => 2*i+1) t (fun i => by omega))
  rw [plus_zero] at v
  apply v.congr
  apply Eventual.all
  intro n
  change oddSums b n + b (2*n+1) = evenSums b n
  rw [odd_eq, minus_plus]

include em C in
theorem leibniz_iff (p : Nonneg b) (h : Falling b) : Summable (alternate b) ↔ b ⟶ᵣ 0 := by
  constructor
  · intro k
    have t : magnitudes (alternate b) ⟶ᵣ mag 0 := (terms_zero k).absolute
    rwa [mag_zero, alternate_mag p] at t
  · intro t
    obtain ⟨s, k, _⟩ := leibniz em C p h t
    exact ⟨s, k⟩

end

end TratadoAnalisis.Chapter14
