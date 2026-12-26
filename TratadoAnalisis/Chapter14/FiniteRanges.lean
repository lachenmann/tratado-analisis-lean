import TratadoAnalisis.Chapter14.Absolute

/-! §14.10.1–3. Una máscara finita registra exactamente los índices ya visitados. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable {f : Nat → Nat} {m K N : Nat}

def reorder (a : RealSeq F) (f : Nat → Nat) : RealSeq F := fun n => a (f n)
def Hits (f : Nat → Nat) (m k : Nat) := ∃ j ≤ m, f j = k

def mask (a : RealSeq F) (f : Nat → Nat) (m : Nat) : RealSeq F :=
  fun k => if ∃ j ≤ m, f j = k then a k else 0

theorem mask_hit (a : RealSeq F) {k : Nat} (h : Hits f m k) : mask a f m k = a k :=
  if_pos h

theorem mask_miss (a : RealSeq F) {k : Nat} (h : ¬ Hits f m k) : mask a f m k = 0 :=
  if_neg h

theorem mask_bound (a : RealSeq F) (f : Nat → Nat) (m k : Nat) :
    mag (mask a f m k) ≤ mag (a k) := by
  unfold mask
  split
  · exact le_rfl
  · rw [mag_zero]
    exact mag_pos _

def singleTerm (a : RealSeq F) (j : Nat) : RealSeq F := fun k => if j = k then a k else 0

theorem single_sum (a : RealSeq F) {j : Nat} (h : j ≤ K) : sums (singleTerm a j) K = a j := by
  have eq : sums (singleTerm a j) j = a j := by
    cases j with
    | zero => rw [sums_zero, singleTerm, if_pos rfl]
    | succ i =>
      have e (n : Nat) (l : n ≤ i) : sums (singleTerm a (i+1)) n = 0 := by
        induction n with
        | zero => rw [sums_zero, singleTerm, if_neg (by omega)]
        | succ n ih => rw [sums_step, ih (by omega), zero_plus, singleTerm, if_neg (by omega)]
      rw [sums_step, e i le_rfl, zero_plus, singleTerm, if_pos rfl]
  exact (stable (a := singleTerm a j) (fun k hk => if_neg (ne_of_lt hk)) K h).trans eq

def DistinctThrough (f : Nat → Nat) (m : Nat) :=
  ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j

theorem mask_step (a : RealSeq F) (h : DistinctThrough f (m+1)) :
    mask a f (m+1) = mask a f m + singleTerm a (f (m+1)) := by
  funext k
  change mask a f (m+1) k = mask a f m k + singleTerm a (f (m+1)) k
  by_cases e : f (m+1) = k
  · have miss : ¬ Hits f m k := by
      rintro ⟨j, hj, v⟩
      have r := h j (m+1) (by omega) le_rfl (v.trans e.symm)
      omega
    rw [mask_hit a (show Hits f (m+1) k from ⟨_, le_rfl, e⟩), mask_miss a miss, zero_plus]
    exact (if_pos e).symm
  · have same : Hits f (m+1) k ↔ Hits f m k := by
      constructor
      · rintro ⟨j, hj, v⟩
        have r : j ≠ m+1 := fun d => e (d ▸ v)
        exact ⟨j, by omega, v⟩
      · rintro ⟨j, hj, v⟩
        exact ⟨j, by omega, v⟩
    rw [singleTerm, if_neg e, plus_zero]
    unfold mask
    unfold Hits at same
    simp only [same]

theorem finite_identity (a : RealSeq F) (d : DistinctThrough f m)
    (b : ∀ j, j ≤ m → f j ≤ K) : sums (reorder a f) m = sums (mask a f m) K := by
  induction m with
  | zero =>
    have e : mask a f 0 = singleTerm a (f 0) := by
      funext k
      unfold mask singleTerm
      simp only [Nat.le_zero, exists_eq_left]
    rw [e, single_sum a (b 0 le_rfl)]
    rfl
  | succ m ih =>
    have t := ih (fun i j hi hj => d i j (by omega) (by omega))
      (fun j hj => b j (by omega))
    rw [mask_step a d, sums_add, sums_step, t]
    change _ = sums (mask a f m) K + sums (singleTerm a (f (m+1))) K
    rw [single_sum a (b _ le_rfl)]
    rfl

theorem finite_abs_bound (a : RealSeq F) (d : DistinctThrough f m)
    (b : ∀ j, j ≤ m → f j ≤ K) :
    sums (magnitudes (reorder a f)) m ≤ sums (magnitudes a) K := by
  change sums (reorder (magnitudes a) f) m ≤ _
  rw [finite_identity _ d b]
  apply sums_le
  intro k _
  unfold mask
  split
  · exact le_rfl
  · exact mag_pos _

theorem capture (s : Function.Surjective f) (N : Nat) :
    ∃ M, ∀ m, M ≤ m → ∀ k, k ≤ N → Hits f m k := by
  induction N with
  | zero =>
    obtain ⟨j, h⟩ := s 0
    exact ⟨j, fun m hm k hk => ⟨j, hm, h.trans (Nat.eq_zero_of_le_zero hk).symm⟩⟩
  | succ N ih =>
    obtain ⟨M, v⟩ := ih
    obtain ⟨j, h⟩ := s (N+1)
    refine ⟨M+j, fun m hm k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with l | rfl
    · exact v m (by omega) k (by omega)
    · exact ⟨j, by omega, h⟩

theorem image_bound (f : Nat → Nat) (m N : Nat) :
    ∃ K, N ≤ K ∧ ∀ j, j ≤ m → f j ≤ K := by
  induction m with
  | zero => exact ⟨N+f 0, by omega, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; omega⟩
  | succ m ih =>
    obtain ⟨K, l, b⟩ := ih
    refine ⟨K+f (m+1), by omega, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with t | rfl
    · exact le_trans (b j (by omega)) (by omega)
    · omega

end

end TratadoAnalisis.Chapter14
