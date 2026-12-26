import TratadoAnalisis.Chapter14.Geometric
import TratadoAnalisis.Chapter14.Comparison

/-! §14.7. Condensación de Cauchy por estimaciones de bloques diádicos. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def dyad : Nat → Nat
  | 0 => 1
  | k+1 => dyad k + dyad k

theorem dyad_step (k : Nat) : dyad (k+1) = dyad k + dyad k := rfl

theorem dyad_unique {d : Nat → Nat} (e : d 0 = 1) (h : ∀ k, d (k+1) = d k + d k) :
    d = dyad := by
  funext k
  induction k with
  | zero => exact e
  | succ k ih => rw [h, ih, dyad_step]

theorem dyad_growth (k : Nat) : k+1 ≤ dyad k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [dyad_step]; omega

theorem dyad_strict (k : Nat) : dyad k < dyad (k+1) := by
  have := dyad_growth k
  rw [dyad_step]
  omega

theorem dyad_num (F : OrderedFieldData.{u}) (k : Nat) :
    num F (dyad k) = powers (1+1) k := by
  induction k with
  | zero => exact num_one F
  | succ k ih => rw [dyad_step, num_add, ih, power_step, times_plus, times_one]

def condensed (a : RealSeq F) : RealSeq F := fun k => num F (dyad k) * a (dyad k)
def chunks (a : RealSeq F) : RealSeq F := fun k => block a (dyad k) (dyad (k+1))

theorem condensed_nn (h : Nonneg a) : Nonneg (condensed a) :=
  fun _ => product_nn (num_nn _ _) (h _)

theorem half_dyad (a : RealSeq F) (k : Nat) :
    halfUnit F * condensed a (k+1) = num F (dyad k) * a (dyad (k+1)) := by
  unfold condensed
  rw [← times_assoc, dyad_step, num_add, times_comm (halfUnit F), plus_times]
  exact congrArg (fun v => v * a (dyad k + dyad k)) (twice_half (num F (dyad k)))

theorem chunk_bounds (h : Falling a) (k : Nat) :
    halfUnit F * condensed a (k+1) ≤ chunks a k ∧ chunks a k ≤ condensed a k := by
  rw [half_dyad]
  exact ⟨block_lower fun _ _ hk => h hk, block_upper fun _ hk _ => h hk.le⟩

theorem telescope (a : RealSeq F) (f : Nat → Nat) (m : Nat) :
    sums (fun k => block a (f k) (f (k+1))) m = block a (f 0) (f (m+1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sums_step, ih, ← block_split]

theorem shifted_sums (a : RealSeq F) (m : Nat) :
    sums (fun k => a (k+1)) m = sums a (m+1) - a 0 := by
  have e : (fun k => a (k+1)) = (fun k => block a k (k+1)) :=
    funext fun k => (recover a k).symm
  rw [e]
  exact telescope a id m

theorem chunks_sum (a : RealSeq F) (m : Nat) :
    sums (chunks a) m = block a 1 (dyad (m+1)) := telescope a dyad m

theorem condensation_bounds (h : Falling a) (m : Nat) :
    halfUnit F * (sums (condensed a) (m+1) - condensed a 0) ≤ block a 1 (dyad (m+1)) ∧
    block a 1 (dyad (m+1)) ≤ sums (condensed a) m := by
  rw [← chunks_sum, ← shifted_sums]
  have t := sums_le (m := m) (a := constant (halfUnit F) * (fun k => condensed a (k+1)))
    (b := chunks a) (fun k _ => (chunk_bounds h k).1)
  rw [sums_scale] at t
  exact ⟨t, sums_le fun k _ => (chunk_bounds h k).2⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C in
theorem condensation (p : Nonneg a) (h : Falling a) : Summable a ↔ Summable (condensed a) := by
  rw [nonneg_iff em C p, nonneg_iff em C (condensed_nn p)]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(M - sums a 1) * (1+1) + condensed a 0, fun m => ?_⟩
    apply le_trans (rising_sums (condensed_nn p) (Nat.le_succ m))
    apply (sub_le_iff _ _ _).mp
    apply (scale _ _ (halfUnit_pos F)).mp
    rw [times_assoc, show (1+1 : El F) * halfUnit F = 1 from times_recip _, times_one, times_comm]
    exact le_trans (condensation_bounds h m).1
      ((translate _ _ _).mpr (hM _))
  · rintro ⟨M, hM⟩
    refine ⟨M + sums a 1, fun n => ?_⟩
    apply le_trans (rising_sums p (show n ≤ dyad (n+1) by have := dyad_growth (n+1); omega))
    exact (sub_le_iff _ _ _).mp (le_trans (condensation_bounds h n).2 (hM n))

include em C in
theorem harmonic_condensation : Diverges (radius F) := by
  intro h
  have t := terms_zero ((condensation em C (fun k => (radius_pos F k).le)
    (radius_falling F)).mp h)
  obtain ⟨n, l⟩ := (t.below (halfUnit_pos F)).witness
  have d := dyad_growth n
  have eq : halfUnit F * (1+1) = 1 := inv_times _
  apply not_lt_of_ge _ l
  apply (scale _ _ (numeral_pos F (dyad n))).mp
  rw [condensed, times_assoc, times_comm (radius F _), radius_cancel, times_one,
    ← times_one (num F (dyad n)), ← eq, ← times_assoc, times_swap (num F _) (halfUnit F)]
  rw [times_comm (halfUnit F), times_plus, times_one, ← num_add]
  exact mul_le_el ((num_le _ _ _).mp (by omega)) (halfUnit_pos F).le

/-- Por crecimiento basta buscar el testigo diádico entre los índices ≤ n. -/
def sparse (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if ∃ k ≤ n, 1 ≤ k ∧ n = dyad k + 1 then 1 else 0

theorem sparse_nn (F : OrderedFieldData.{u}) : Nonneg (sparse F) := by
  intro n
  unfold sparse
  split
  · exact (pos_one F).le
  · exact le_rfl

theorem sparse_example (F : OrderedFieldData.{u}) :
    Summable (condensed (sparse F)) ∧ Diverges (sparse F) := by
  constructor
  · refine ⟨_, finite_sum (N := 0) ?_⟩
    rintro (_ | k) hk
    · exact (Nat.lt_irrefl 0 hk).elim
    · have miss : ¬ ∃ j ≤ dyad (k+1), 1 ≤ j ∧ dyad (k+1) = dyad j + 1 := by
        rintro ⟨_ | j, _, hj, e⟩
        · omega
        · rw [dyad_step, dyad_step j] at e
          omega
      rw [condensed, sparse, if_neg miss, times_zero]
  · intro h
    obtain ⟨n, k⟩ := (terms_zero h).below (pos_one F)
    have d := dyad_growth (n+1)
    have t : sparse F (dyad (n+1)+1) < 1 := k _ (by omega)
    rw [sparse, if_pos ⟨n+1, by omega, by omega, rfl⟩] at t
    exact (lt_irrefl _) t

end

end TratadoAnalisis.Chapter14
