import TratadoAnalisis.Chapter14.FiniteRanges

/-! §14.10.3–5. Captura de prefijos y conservación de ambas sumas. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable {f : Nat → Nat} {N m K : Nat}

def Matches (a b : RealSeq F) (f : Nat → Nat) (m : Nat) :=
  ∀ j, j ≤ m → b j = a (f j)

theorem sums_match (h : ∀ j, j ≤ m → a j = b j) : sums a m = sums b m :=
  le_antisymm (sums_le fun i hi => le_of_eq (h i hi))
    (sums_le fun i hi => le_of_eq (h i hi).symm)

theorem mask_prefix (a : RealSeq F) (k : ∀ j, j ≤ N → Hits f m j) :
    sums (mask a f m) N = sums a N :=
  sums_match fun j hj => mask_hit a (k j hj)

theorem tail_estimate (d : DistinctThrough f m) (bnd : ∀ j, j ≤ m → f j ≤ K)
    (v : Matches a b f m) (k : ∀ j, j ≤ N → Hits f m j) (l : N ≤ K) :
    mag (sums b m - sums a N) ≤ block (magnitudes a) N K := by
  have eq : sums b m = sums (mask a f m) K :=
    (sums_match (b := reorder a f) v).trans (finite_identity a d bnd)
  rw [eq, ← mask_prefix a k]
  exact le_trans (block_triangle _ l) (blocks_le l fun i _ _ => mask_bound a f m i)

/-- Basta conocer una enumeración finita para cada prefijo suficientemente largo. -/
def Captures (a b : RealSeq F) :=
  ∀ N : Nat, ∃ M, ∀ m, M ≤ m → ∃ f, DistinctThrough f m ∧ Matches a b f m ∧
    ∀ j, j ≤ N → Hits f m j

theorem perm_captures (a : RealSeq F) (p : Function.Bijective f) :
    Captures a (reorder a f) := by
  intro N
  obtain ⟨M, k⟩ := capture p.2 N
  exact ⟨M, fun m hm => ⟨f, fun _ _ _ _ e => p.1 e, fun _ _ => rfl, k m hm⟩⟩

theorem captured_tail (a : RealSeq F) (p : Function.Bijective f) (N : Nat) :
    ∃ M, ∀ m, M ≤ m → ∃ K, N ≤ K ∧ (∀ j, j ≤ m → f j ≤ K) ∧
      0 ≤ block (magnitudes a) N K ∧
      mag (sums (reorder a f) m - sums a N) ≤ block (magnitudes a) N K := by
  obtain ⟨M, k⟩ := capture p.2 N
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨K, h, e⟩ := image_bound f m N
  exact ⟨K, h, e, block_nn (magnitudes_nn _) h,
    tail_estimate (fun _ _ _ _ r => p.1 r) e (fun _ _ => rfl) (k m hm) h⟩

theorem captured_sum (h : Absolute a) (t : SumsTo a x) (p : Captures a b) :
    SumsTo b x := by
  intro ε e
  obtain ⟨N, k⟩ := small_blocks h _ (half_pos e)
  obtain ⟨L, u⟩ := t _ (half_pos e)
  obtain ⟨M, v⟩ := p (N+L)
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨f, d, w, r⟩ := v m hm
  obtain ⟨K, l, z⟩ := image_bound f m (N+L+1)
  have bnd := tail_estimate d z w r (by omega)
  have s := k (N+L) K (by omega) l
  change mag (sums b m - x) < ε
  rw [← sub_chain _ (sums a (N+L)) _]
  exact error_add (lt_of_le_of_lt (le_trans bnd (sides _).2) s) (u _ (by omega))

theorem captured_absolute (p : Captures a b) : Captures (magnitudes a) (magnitudes b) := by
  intro N
  obtain ⟨M, h⟩ := p N
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨f, d, k, r⟩ := h m hm
  exact ⟨f, d, fun i hi => congrArg mag (k i hi), r⟩

theorem both_sums (p : Captures a b) (h : SumsTo a x) (k : SumsTo (magnitudes a) y) :
    SumsTo b x ∧ SumsTo (magnitudes b) y := by
  have l : Absolute (magnitudes a) := by
    rw [Absolute, magnitudes_eq (magnitudes_nn a)]
    exact ⟨y, k⟩
  exact ⟨captured_sum ⟨y,k⟩ h p, captured_sum l k (captured_absolute p)⟩

theorem rearrangement (p : Function.Bijective f) (h : SumsTo a x)
    (k : SumsTo (magnitudes a) y) :
    SumsTo (reorder a f) x ∧ SumsTo (magnitudes (reorder a f)) y :=
  both_sums (perm_captures a p) h k

theorem finite_support (p : Function.Bijective f) (e : ∀ j, N ≤ j → f j = j)
    (h : SumsTo a x) : SumsTo (reorder a f) x := by
  apply Tends.congr h
  refine ⟨N, fun m hm => ?_⟩
  have bnd (j : Nat) (hj : j ≤ m) : f j ≤ m := by
    rcases le_or_gt (f j) m with t | t
    · exact t
    have q : f j = j := p.1 (e _ (by omega))
    exact q.symm ▸ hj
  have hits (j : Nat) (hj : j ≤ m) : Hits f m j := by
    obtain ⟨i, rfl⟩ := p.2 j
    rcases le_or_gt i m with t | t
    · exact ⟨i, t, rfl⟩
    rw [e i (by omega)] at hj
    exact ⟨i, hj, rfl⟩
  exact (mask_prefix a hits).symm.trans (finite_identity a (fun _ _ _ _ r => p.1 r) bnd).symm

end

end TratadoAnalisis.Chapter14
