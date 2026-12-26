import TratadoAnalisis.Chapter14.Comparison

/-! §14.8. Convergencia absoluta y ejemplo condicional por parejas armónicas. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def magnitudes (a : RealSeq F) : RealSeq F := fun n => mag (a n)
def Absolute (a : RealSeq F) := Summable (magnitudes a)
def Conditional (a : RealSeq F) := Summable a ∧ ¬ Absolute a

theorem magnitudes_nn (a : RealSeq F) : Nonneg (magnitudes a) := fun n => mag_pos (a n)

theorem magnitudes_eq (h : Nonneg a) : magnitudes a = a :=
  funext fun n => mag_of_nonneg (h n)

theorem finite_triangle (a : RealSeq F) (n : Nat) :
    mag (sums a n) ≤ sums (magnitudes a) n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (mag_add _ _) (add_le_add_el ih le_rfl)

theorem block_triangle (a : RealSeq F) {n m : Nat} (h : n ≤ m) :
    mag (block a n m) ≤ block (magnitudes a) n m := by
  induction m, h using Nat.le_induction with
  | base => rw [block_same, block_same, mag_zero]
  | succ m _ ih =>
    rw [block_step, block_step]
    exact le_trans (mag_add _ _) (add_le_add_el ih le_rfl)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem absolute_summable (h : Absolute a) : Summable a := by
  apply (series_cauchy em C).mpr
  intro ε e
  obtain ⟨N, k⟩ := small_blocks h ε e
  exact ⟨N, fun n m hn hm => lt_of_le_of_lt
    (le_trans (block_triangle a hm.le) (sides _).2) (k n m hn hm)⟩

omit C in
theorem absolute_bound (h : SumsTo a x) (k : SumsTo (magnitudes a) y) : mag x ≤ y :=
  limit_order em (Tends.absolute h) k (Eventual.all (finite_triangle a))

theorem domination (h : Eventual (fun n => mag (a n) ≤ b n)) (k : Summable b) :
    Absolute a := compare_eventual em C (magnitudes_nn a) h k

theorem absolute_divergence (p : Nonneg b) (h : Eventual (fun n => b n ≤ mag (a n)))
    (k : Diverges b) : ¬ Absolute a :=
  compare_divergence em C p h k

theorem absolute_add (h : Absolute a) (k : Absolute b) : Absolute (a+b) :=
  domination em C (Eventual.all fun n => mag_add (a n) (b n)) (add_series h k)

omit em C in
theorem absolute_scale (h : Absolute a) (x : El F) : Absolute (constant x * a) := by
  have e : magnitudes (constant x * a) = constant (mag x) * magnitudes a :=
    funext fun n => mag_mul x (a n)
  rw [Absolute, e]
  exact scale_series h _

omit em C in
theorem interlace (h : (fun n => a (2*n)) ⟶ᵣ x)
    (k : (fun n => a (2*n+1)) ⟶ᵣ x) : a ⟶ᵣ x := by
  intro ε e
  obtain ⟨N, t⟩ := (h ε e).and (k ε e)
  refine ⟨2*N, fun n hn => ?_⟩
  have p := t (n/2) (by omega)
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with d | d
  · exact (congrArg (fun m => mag (a m - x) < ε) d).mpr p.1
  · exact (congrArg (fun m => mag (a m - x) < ε) d).mpr p.2

omit em C in
theorem pair_sum (a : RealSeq F) (k : Nat) :
    sums a (2*k+1) = sums (fun n => a (2*n) + a (2*n+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sums_step, sums_step a (2*k+1), ih,
      plus_assoc, sums_step _ k, show 2*(k+1) = 2*k+1+1 by omega]

def paired (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if n%2 = 0 then radius F (n/2) else -radius F (n/2)

omit em C in
theorem paired_even (F : OrderedFieldData.{u}) (k : Nat) : paired F (2*k) = radius F k := by
  rw [paired, if_pos (by omega), show 2*k/2 = k by omega]

omit em C in
theorem paired_odd (F : OrderedFieldData.{u}) (k : Nat) : paired F (2*k+1) = -radius F k := by
  rw [paired, if_neg (by omega), show (2*k+1)/2 = k by omega]

omit em C in
theorem paired_sums (F : OrderedFieldData.{u}) (k : Nat) :
    sums (paired F) (2*k) = radius F k ∧ sums (paired F) (2*k+1) = 0 := by
  have step (i : Nat) (h : sums (paired F) (2*i) = radius F i) :
      sums (paired F) (2*i+1) = 0 := by rw [sums_step, h, paired_odd, plus_neg]
  suffices h : sums (paired F) (2*k) = radius F k from ⟨h, step k h⟩
  induction k with
  | zero => exact paired_even F 0
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sums_step, step k ih, zero_plus,
      show 2*k+1+1 = 2*(k+1) by omega, paired_even]

theorem paired_conditional : SumsTo (paired F) 0 ∧ Conditional (paired F) := by
  have t : SumsTo (paired F) 0 := interlace
    ((radius_zero em C).congr (Eventual.all fun k => (paired_sums F k).1.symm))
    ((tends_constant _).congr (Eventual.all fun k => (paired_sums F k).2.symm))
  refine ⟨t, ⟨0, t⟩, fun h => harmonic_diverges F ?_⟩
  obtain ⟨x, hx⟩ := h
  have e := reindex (f := fun k => 2*k+1) hx (fun k => by omega)
  have id : (fun k => sums (magnitudes (paired F)) (2*k+1)) = sums (radius F + radius F) := by
    funext k
    rw [pair_sum]
    apply congrArg (fun s => sums s k)
    funext i
    change mag (paired F (2*i)) + mag (paired F (2*i+1)) = _
    rw [paired_even, paired_odd, mag_neg, mag_of_nonneg (radius_pos F i).le]
    rfl
  have d : radius F + radius F = constant (1 + 1) * radius F := by
    funext n
    change radius F n + radius F n = (1+1) * radius F n
    rw [plus_times, one_times]
  rw [id, d] at e
  exact (scale_iff (ne_of_gt (two_pos F))).mp ⟨x,e⟩

end

end TratadoAnalisis.Chapter14
