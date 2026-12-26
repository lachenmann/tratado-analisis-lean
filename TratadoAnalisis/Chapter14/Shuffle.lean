import TratadoAnalisis.Chapter14.Rearrangements

/-! §14.10.6. Dos términos positivos y uno negativo por cada triple de índices. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

/-- Las tres clases residuales enumeran los pares 4k, 4k+2 y los impares. -/
def shuffle (n : Nat) :=
  if n%3 = 0 then 4*(n/3) else if n%3 = 1 then 4*(n/3)+2 else 2*(n/3)+1

theorem shuffle_values (n : Nat) :
    shuffle (3*n) = 4*n ∧ shuffle (3*n+1) = 4*n+2 ∧ shuffle (3*n+2) = 2*n+1 := by
  unfold shuffle
  constructor
  · split <;> omega
  constructor <;> split <;> first | omega | split <;> omega

theorem shuffle_bijective : Function.Bijective shuffle := by
  constructor
  · intro i j h
    unfold shuffle at h
    split at h <;> split at h <;> first | omega | split at h <;> first | omega | split at h <;> omega
  · intro n
    rcases show n = 4*(n/4) ∨ n = 4*(n/4)+2 ∨ n = 2*(n/2)+1 by omega with e | e | e
    · exact ⟨_, (shuffle_values (n/4)).1.trans e.symm⟩
    · exact ⟨_, (shuffle_values (n/4)).2.1.trans e.symm⟩
    · exact ⟨_, (shuffle_values (n/2)).2.2.trans e.symm⟩

def shuffled (F : OrderedFieldData.{u}) := reorder (paired F) shuffle

theorem shuffled_terms (F : OrderedFieldData.{u}) (n : Nat) :
    shuffled F (3*n) = radius F (2*n) ∧ shuffled F (3*n+1) = radius F (2*n+1) ∧
      shuffled F (3*n+2) = -radius F n := by
  unfold shuffled reorder
  obtain ⟨i, j, k⟩ := shuffle_values n
  rw [i, j, k, show 4*n+2 = 2*(2*n+1) by omega, show 4*n = 2*(2*n) by omega,
    paired_even, paired_even, paired_odd]
  exact ⟨rfl, rfl, rfl⟩

theorem harmonic_increment (F : OrderedFieldData.{u}) (n : Nat) :
    harmonicBlock F (n+1) = harmonicBlock F n + radius F (2*n+2) +
      radius F (2*n+3) - radius F (n+1) := by
  unfold harmonicBlock block
  rw [show 2*(n+1)+1 = 2*n+3 by omega, sums_step _ (2*n+2), sums_step _ (2*n+1),
    sums_step _ n]
  apply plus_cancel (z := sums (radius F) n + radius F (n+1))
  rw [minus_plus, plus_comm (sums _ n), ← plus_assoc, minus_plus,
    plus_swap _ _ (sums _ n), plus_swap _ _ (sums _ n), minus_plus]

theorem shuffled_blocks (F : OrderedFieldData.{u}) (n : Nat) :
    sums (shuffled F) (3*n+2) = harmonicBlock F n := by
  induction n with
  | zero =>
    obtain ⟨i,j,k⟩ := shuffled_terms F 0
    rw [sums_step, sums_step, sums_zero, i, j, k]
    rfl
  | succ n ih =>
    obtain ⟨i,j,k⟩ := shuffled_terms F (n+1)
    have step : sums (shuffled F) (3*(n+1)) =
        sums (shuffled F) (3*n+2) + radius F (2*(n+1)) := by
      rw [← i, show 3*(n+1) = 3*n+2+1 by omega, sums_step]
    rw [sums_step, sums_step, k, j, step, ih, harmonic_increment,
      show 2*(n+1) = 2*n+2 by omega]
    rfl

theorem radius_pair (F : OrderedFieldData.{u}) (n : Nat) :
    radius F (2*n+1) + radius F (2*n+1) = radius F n := by
  apply times_cancel (ne_of_gt (numeral_pos F n))
  rw [times_comm, times_plus, radius_double, unit_split, times_comm, radius_cancel]

theorem harmonic_rising (F : OrderedFieldData.{u}) : Rising (harmonicBlock F) := by
  apply rising_steps
  intro n
  rw [harmonic_increment, ← translate _ _ (radius F (n+1)), minus_plus, plus_assoc]
  apply add_le_add_el le_rfl
  have e := radius_pair F (n+1)
  rw [show 2*(n+1)+1 = 2*n+3 by omega] at e
  rw [← e]
  exact add_le_add_el (radius_falling F (by omega)) le_rfl

theorem interlace_three (h : (fun n => a (3*n)) ⟶ᵣ x)
    (k : (fun n => a (3*n+1)) ⟶ᵣ x) (l : (fun n => a (3*n+2)) ⟶ᵣ x) :
    a ⟶ᵣ x := by
  intro ε e
  obtain ⟨N, hN⟩ := ((h ε e).and ((k ε e).and (l ε e)))
  refine ⟨3*N, fun n hn => ?_⟩
  have t := hN (n/3) (by omega)
  have r (m : Nat) (eq : n = m) (b : mag (a m - x) < ε) : mag (a n - x) < ε := eq.symm ▸ b
  rcases show n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega with d | d | d
  · exact r _ d t.1
  · exact r _ d t.2.1
  · exact r _ d t.2.2

theorem previous_sum {f : Nat → Nat} (h : (fun n => sums a (f n + 1)) ⟶ᵣ x)
    (k : (fun n => a (f n + 1)) ⟶ᵣ 0) : (fun n => sums a (f n)) ⟶ᵣ x := by
  have t := h.sub k
  rw [minus_zero] at t
  apply t.congr
  apply Eventual.all
  intro n
  change sums a (f n+1) - a (f n+1) = _
  apply plus_cancel (z := a (f n+1))
  rw [minus_plus, sums_step]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem shuffled_limit : ∃ x : El F, halfUnit F ≤ x ∧ SumsTo (shuffled F) x := by
  let b : UpperBounded (harmonicBlock F) := ⟨1, fun k => (harmonic_bounds F k).2⟩
  have t := rising_limit em C (harmonic_rising F) b
  refine ⟨_, limit_order em (tends_constant _) t (Eventual.all fun k => (harmonic_bounds F k).1), ?_⟩
  have l : (fun n => sums (shuffled F) (3*n+2)) ⟶ᵣ upper C b 0 :=
    t.congr (Eventual.all fun n => (shuffled_blocks F n).symm)
  have r := (radius_zero em C).neg
  have z : -(0 : El F) = 0 := (neg_eq (plus_zero (0 : El F))).symm
  rw [z] at r
  have s := previous_sum (f := fun n => 3*n+1) l
    (r.congr (Eventual.all fun n => (shuffled_terms F n).2.2.symm))
  have u := reindex (f := fun n => 2*n+1) (radius_zero em C) (fun n => by omega)
  exact interlace_three (previous_sum (f := fun n => 3*n) s
    (u.congr (Eventual.all fun n => (shuffled_terms F n).2.1.symm))) s l

theorem changed_sum : ∃ (a : RealSeq F) (f : Nat → Nat) (x : El F),
    Conditional a ∧ SumsTo a 0 ∧ Function.Bijective f ∧ 0 < x ∧ SumsTo (reorder a f) x := by
  obtain ⟨x, p, t⟩ := shuffled_limit em C
  exact ⟨paired F, shuffle, x, (paired_conditional em C).2, (paired_conditional em C).1,
    shuffle_bijective, lt_of_lt_of_le (halfUnit_pos F) p, t⟩

end

end TratadoAnalisis.Chapter14
