import TratadoAnalisis.Chapter13.Limits

/-! §§13.4–13.5. Acotación y álgebra de límites. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.AbsoluteValue
open AbstractCompleteness.Chapter04Intervals

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def UpperBounded (a : RealSeq F) := ∃ u, ∀ n, a n ≤ u
def LowerBounded (a : RealSeq F) := ∃ l, ∀ n, l ≤ a n
def Bounded (a : RealSeq F) := UpperBounded a ∧ LowerBounded a

theorem bounded_iff : Bounded a ↔ ∃ M, 0 ≤ M ∧ ∀ n, mag (a n) ≤ M := by
  constructor
  · rintro ⟨⟨u, hu⟩, l, hl⟩
    have bigger : ∃ M, mag u ≤ M ∧ mag l ≤ M := by
      rcases comparable (mag u) (mag l) with t | t
      · exact ⟨_, t, le_rfl⟩
      · exact ⟨_, le_rfl, t⟩
    obtain ⟨M, h, k⟩ := bigger
    refine ⟨M, le_trans (mag_pos u) h, fun n => (mag_le _ _).mpr ?_⟩
    exact ⟨le_trans ((mag_le _ _).mp k).1 (hl n), le_trans (hu n) ((mag_le _ _).mp h).2⟩
  · rintro ⟨M, _, h⟩
    exact ⟨⟨M, fun n => ((mag_le _ _).mp (h n)).2⟩,
      -M, fun n => ((mag_le _ _).mp (h n)).1⟩

theorem prefix_bound (a : RealSeq F) (N : Nat) :
    ∃ B, 0 ≤ B ∧ ∀ n, n < N → mag (a n) ≤ B := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ N ih =>
    obtain ⟨B, hb, h⟩ := ih
    rcases comparable B (mag (a N)) with k | k
    · refine ⟨_, mag_pos (a N), fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with l | rfl
      · exact le_trans (h n l) k
      · exact le_rfl
    · refine ⟨B, hb, fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with l | rfl
      · exact h n l
      · exact k

theorem bounded_of_eventual (h : Eventual (fun n => mag (a n) ≤ x)) : Bounded a := by
  obtain ⟨N, hn⟩ := h
  obtain ⟨B, hb, hB⟩ := prefix_bound a N
  apply bounded_iff.mpr
  rcases comparable B x with l | l
  · refine ⟨_, le_trans hb l, fun n => ?_⟩
    exact (Nat.lt_or_ge n N).elim (fun k => le_trans (hB n k) l) (hn n)
  · refine ⟨B, hb, fun n => ?_⟩
    exact (Nat.lt_or_ge n N).elim (hB n) (fun k => le_trans (hn n k) l)

theorem bounded_near (h : Eventual (fun n => mag (a n - x) < y)) : Bounded a := by
  apply bounded_of_eventual (x := y + mag x)
  apply h.mono
  intro n hn
  have k := mag_add (a n - x) x
  rw [minus_plus] at k
  exact le_trans k ((translate _ _ _).mpr hn.le)

theorem Tends.bounded (h : a ⟶ᵣ x) : Bounded a := bounded_near (h 1 (pos_one F))

theorem Tends.add (h : a ⟶ᵣ x) (k : b ⟶ᵣ y) : a + b ⟶ᵣ x + y := by
  intro ε e
  apply ((h _ (half_pos e)).and (k _ (half_pos e))).mono
  intro n t
  change mag ((a n + b n) - (x + y)) < ε
  rw [← minus_sum]
  exact error_add t.1 t.2

theorem Tends.neg (h : a ⟶ᵣ x) : -a ⟶ᵣ -x := by
  intro ε e
  apply (h ε e).mono
  intro n k
  have eq : -a n - -x = -(a n - x) := by
    change -a n + - -x = _
    rw [neg_neg_el, plus_comm, opp_diff]
    rfl
  change mag (-a n - -x) < ε
  rwa [eq, mag_neg]

theorem Tends.sub (h : a ⟶ᵣ x) (k : b ⟶ᵣ y) : a - b ⟶ᵣ x - y := h.add k.neg

theorem Tends.absolute (h : a ⟶ᵣ x) : (fun n => mag (a n)) ⟶ᵣ mag x :=
  fun ε e => (h ε e).mono fun n k => lt_of_le_of_lt (reverse_triangle (a n) x) k

/-- Una cota estrictamente positiva permite dividir sin excluir la sucesión nula. -/
theorem product_error (ha : Bounded a) (h : b ⟶ᵣ y) (e : 0 < x) :
    Eventual (fun n => mag (a n * (b n - y)) < x) := by
  obtain ⟨M, hm, hM⟩ := bounded_iff.mp ha
  have l := lt_plus M (pos_one F)
  have p := lt_of_le_of_lt hm l
  apply (h _ (mul_pos_el e (recip_pos p))).mono
  intro n k
  rw [mag_mul]
  have t := (scale_lt _ _ p).mpr k
  rw [div_cancel, times_comm] at t
  exact lt_of_le_of_lt (mul_le_el (le_trans (hM n) l.le) (mag_pos _)) t

theorem Tends.mul (h : a ⟶ᵣ x) (k : b ⟶ᵣ y) : a * b ⟶ᵣ x * y := by
  intro ε e
  apply ((product_error h.bounded k (half_pos e)).and
    (product_error (tends_constant y).bounded h (half_pos e))).mono
  intro n t
  have r := error_add t.1 t.2
  change mag (a n * (b n - y) + y * (a n - x)) < ε at r
  rw [times_minus, times_minus, times_comm y, times_comm y x, sub_chain] at r
  exact r

theorem Tends.const_mul (h : a ⟶ᵣ x) (y : El F) : constant y * a ⟶ᵣ y * x :=
  (tends_constant y).mul h

end

end TratadoAnalisis.Chapter13
