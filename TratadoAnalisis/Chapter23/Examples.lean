import TratadoAnalisis.Chapter23.Majorant

/-! §§23.1.7, 23.6.6–7 y 23.7.7. Potencias, telescopaje y picos armónicos. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

abbrev unitInterval (F : OrderedFieldData.{u}) := closedSegment (0 : El F) 1

def rightEnd (F : OrderedFieldData.{u}) : Point (unitInterval F) :=
  ⟨1, (pos_one F).le, le_rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

def stepAtOne (F : OrderedFieldData.{u}) : RFun (unitInterval F) :=
  fun x => piece em (x.val = 1) 1 0

include C in
theorem power_pointwise : Pointwise (powerFun (unitInterval F)) (stepAtOne em F) := by
  intro x
  change powers x.val ⟶ᵣ piece em (x.val = 1) 1 0
  rcases em (x.val = 1) with h | h
  · rw [piece_yes em h, h]
    exact (tends_constant 1).congr (Eventual.all fun n => (power_one F n).symm)
  · rw [piece_no em h]
    apply powers_zero em C
    rw [mag_of_nonneg x.property.1]
    exact lt_of_le_of_ne x.property.2 h

theorem step_discontinuous (F : OrderedFieldData.{u}) :
    ¬ ContAt (stepAtOne em F) (rightEnd F) := by
  intro h
  obtain ⟨r, hr⟩ := h (unitRad F)
  obtain ⟨x, hx, t⟩ := (endpoints (pos_one F)).2 r
  have k := hr ⟨x, segment_sub hx⟩ t
  change mag (piece em (x = 1) 1 0 - piece em ((1 : El F) = 1) 1 0) < (1 : El F) at k
  rw [piece_no em (ne_of_lt hx.2), piece_yes em rfl, dist_symm, minus_zero, mag_one] at k
  exact lt_irrefl _ k

theorem power_not_uniform (F : OrderedFieldData.{u}) :
    ¬ UniformLimit (powerFun (unitInterval F)) (stepAtOne em F) :=
  fun h => step_discontinuous em F (h.cont (continuous_power _) _)

def differences (s : FunSeq D) : FunSeq D
  | 0 => s 0
  | n+1 => subFun (s (n+1)) (s n)

theorem telescope (s : FunSeq D) : partialSums (differences s) = s := by
  symm
  refine partial_unique rfl ?_
  intro n
  funext x
  change s (n+1) x = s n x + (s (n+1) x - s n x)
  rw [plus_comm, minus_plus]

include C in
theorem power_series_example :
    let s := differences (powerFun (unitInterval F))
    (∀ n, Cont (s n)) ∧ Pointwise (partialSums s) (stepAtOne em F) ∧
      ¬ UniformSummable s ∧ ¬ ContAt (stepAtOne em F) (rightEnd F) := by
  intro s
  have k : Pointwise (partialSums s) (stepAtOne em F) := by
    rw [show partialSums s = _ from telescope (powerFun (unitInterval F))]
    exact power_pointwise em C
  refine ⟨?_, k, ?_, step_discontinuous em F⟩
  · intro n
    cases n with
    | zero => exact continuous_power _ 0
    | succ n => exact (continuous_power _ _).sub (continuous_power _ _)
  · rintro ⟨f, hf⟩
    rw [hf.pointwise.unique em k, show partialSums s = _ from telescope (powerFun (unitInterval F))] at hf
    exact power_not_uniform em F hf

def harmonicConstants (F : OrderedFieldData.{u}) : FunSeq (unitInterval F) :=
  fun n => constFun _ (radius F n)

include em C in
theorem harmonic_example :
    (∀ n, Cont (harmonicConstants F n)) ∧
    UniformLimit (harmonicConstants F) (constFun _ 0) ∧
    ∀ x, Diverges (atPoint (harmonicConstants F) x) := by
  refine ⟨fun _ => continuous_const _ _, ?_, fun _ => harmonic_diverges F⟩
  intro ε e
  obtain ⟨N, k⟩ := radius_zero em C ε e
  exact ⟨N, fun n hn _ => k n hn⟩

def numeralDomain (F : OrderedFieldData.{u}) : Set (El F) := {x | ∃ n, x = num F n}

def harmonicPeaks (F : OrderedFieldData.{u}) : FunSeq (numeralDomain F) :=
  fun n x => piece em (x.val = num F n) (radius F n) 0

theorem peaks_nonnegative (n : Nat) (x : Point (numeralDomain F)) :
    0 ≤ harmonicPeaks em F n x := by
  unfold harmonicPeaks
  rcases em (x.val = num F n) with h | h
  · rw [piece_yes em h]
    exact (radius_pos F n).le
  · rw [piece_no em h]

theorem peaks_partial (n j : Nat) (x : Point (numeralDomain F)) (hx : x.val = num F j) :
    partialSums (harmonicPeaks em F) n x = if j ≤ n then radius F j else 0 := by
  have eq (k : Nat) : x.val = num F k ↔ j = k := by
    rw [hx]
    exact ⟨fun h => Nat.le_antisymm ((num_le F _ _).mpr h.le) ((num_le F _ _).mpr h.ge),
      fun h => h ▸ rfl⟩
  induction n with
  | zero =>
    change piece em (x.val = num F 0) (radius F 0) 0 = _
    by_cases h : j ≤ 0
    · rw [piece_yes em ((eq _).mpr (Nat.eq_zero_of_le_zero h)), if_pos h, Nat.eq_zero_of_le_zero h]
    · rw [piece_no em (fun t => h ((eq _).mp t).le), if_neg h]
  | succ n ih =>
    change partialSums (harmonicPeaks em F) n x +
      piece em (x.val = num F (n+1)) (radius F (n+1)) 0 = _
    rw [ih]
    by_cases h : j = n+1
    · rw [piece_yes em ((eq _).mpr h), h, if_neg (Nat.not_succ_le_self _),
        if_pos le_rfl, zero_plus]
    · rw [piece_no em (fun t => h ((eq _).mp t)), plus_zero]
      have w : j ≤ n + 1 ↔ j ≤ n :=
        ⟨fun k => Nat.le_of_lt_succ (lt_of_le_of_ne k h),fun k => Nat.le.step k⟩
      simp only [w]

include C in
theorem m_not_necessary :
    UniformAbsolute (harmonicPeaks em F) ∧
    ¬ ∃ M : RealSeq F, Nonneg M ∧ Summable M ∧ ∀ n x, mag (harmonicPeaks em F n x) ≤ M n := by
  have eq : magnitudes (harmonicPeaks em F) = harmonicPeaks em F :=
    funext fun n => funext fun x => mag_of_nonneg (peaks_nonnegative em n x)
  constructor
  · rw [UniformAbsolute, eq]
    apply (uniform_series_cauchy em C).mpr
    intro ε e
    obtain ⟨N, t⟩ := (radius_zero em C).below e
    refine ⟨N, fun n m hn hm x => ?_⟩
    obtain ⟨j, hj⟩ := x.property
    change mag (partialSums (harmonicPeaks em F) m x - partialSums (harmonicPeaks em F) n x) < ε
    rw [peaks_partial em m j x hj, peaks_partial em n j x hj]
    by_cases h : j ≤ n
    · rw [if_pos h, if_pos (le_trans h hm.le), sub_same, mag_zero]
      exact e
    rw [if_neg h, minus_zero]
    by_cases k : j ≤ m
    · rw [if_pos k, mag_of_nonneg (radius_pos F j).le]
      exact t j (le_trans hn (Nat.le_of_not_ge h))
    rw [if_neg k, mag_zero]
    exact e
  · rintro ⟨M, _, hM, h⟩
    apply harmonic_diverges F
    refine compare_eventual em C (fun n => (radius_pos F n).le) (Eventual.all ?_) hM
    intro n
    have t := h n ⟨num F n, n, rfl⟩
    change mag (piece em (num F n = num F n) (radius F n) 0) ≤ M n at t
    rwa [piece_yes em rfl, mag_of_nonneg (radius_pos F n).le] at t

end

end TratadoAnalisis.Chapter23
