import TratadoAnalisis.Chapter24.Uniform

/-! §24.7.1–4. Transformación formal, absorción geométrica e identidad de radios. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

def formalDeriv (A : RealSeq F) : RealSeq F := fun n => num F (n+1) * A (n+1)

theorem linear_sum_bound (p : 0 ≤ x) (h : x < 1) (n : Nat) :
    num F (n+1) * powers x n ≤ sums (powers x) n := by
  induction n with
  | zero => rw [num_one, one_times, sums_zero]
  | succ n ih =>
    rw [num_add F (n+1) 1, num_one, plus_times, one_times, sums_step]
    have k := mul_left h.le (power_nn p n)
    rw [times_one] at k
    exact add_le_add_el (le_trans (mul_left k (num_nn F (n+1))) ih) le_rfl

theorem linear_absorption {q s : El F} (p : 0 ≤ q) (k : q < s) :
    ∃ B : El F, 0 < B ∧ (1 - q * recip s (ne_of_gt (lt_of_le_of_lt p k))) * B = 1 ∧
      ∀ n, num F (n+1) * powers q n ≤ B * powers s n := by
  have ps := lt_of_le_of_lt p k
  let z := q * recip s (ne_of_gt ps)
  have e : z*s = q := div_cancel _ _
  have hz : z < 1 := (scale_lt _ _ ps).mp (by rw [e, one_times]; exact k)
  have pz : 0 ≤ z := product_nn p (recip_pos ps).le
  have b := (sub_pos_iff _ _).mpr hz
  refine ⟨_, recip_pos b, times_recip _, fun n => ?_⟩
  have w : sums (powers z) n ≤ recip (1-z) (ne_of_gt b) := by
    apply (Chapter12.scale _ _ b).mp
    rw [times_comm, geometric_identity, inv_times, sub_le_iff]
    exact add_bound _ (power_nn pz _)
  have u := mul_le_el (le_trans (linear_sum_bound pz hz n) w) (power_nn ps.le n)
  rwa [times_assoc, ← power_mul, e] at u

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {M q : El F}

theorem derivative_bound (hr : 0 < r) (hm : 0 < M) (p : 0 ≤ q) (k : q < 1)
    (h : ∀ n, mag (A n) * powers r n ≤ M * powers q n) :
    ∃ B s : El F, 0 < B ∧ 0 < s ∧ s < 1 ∧
      ∀ n, mag (formalDeriv A n) * powers r n ≤ B * powers s n := by
  obtain ⟨s, hs, t⟩ := between_el k
  obtain ⟨L, pL, _, hb⟩ := linear_absorption p hs
  refine ⟨M * L * recip r (ne_of_gt hr), s,
    mul_pos_el (mul_pos_el hm pL) (recip_pos hr), lt_of_le_of_lt p hs, t, fun n => ?_⟩
  apply (Chapter12.scale _ _ hr).mp
  rw [formalDeriv, mag_mul, mag_of_nonneg (numeral_pos F n).le,
    times_assoc, ← power_step, times_assoc, times_swap _ (powers s n), div_cancel]
  have w := h (n+1)
  rw [power_step q] at w
  have l := mul_left k.le (power_nn p n)
  rw [times_one] at l
  apply le_trans (mul_left (le_trans w (mul_left l hm.le)) (num_nn F _))
  rw [← times_assoc, times_comm (num F _), times_assoc, times_assoc]
  exact mul_left (hb n) hm.le

include em C in
theorem summable_of_geometric (h : 0 ≤ r) (p : 0 ≤ q) (k : q < 1)
    (t : Eventual (fun n => mag (A n) * powers r n ≤ M * powers q n)) :
    Summable (fun n => A n * powers r n) := by
  apply absolute_summable em C
  apply domination em C _ (show Summable (constant M * powers q) from
    ⟨_, scaled_geo_sums em C M p k⟩)
  apply t.mono
  intro n hn
  change mag (A n * powers r n) ≤ M * powers q n
  rwa [mag_mul, mag_of_nonneg (power_nn h n)]

include em C in
theorem derivative_converges (hr : 0 < r) (h : InteriorRadius A r) :
    Summable (fun n => formalDeriv A n * powers r n) := by
  obtain ⟨_, _, hm, p, k, w⟩ := radial_bound hr.le h
  obtain ⟨_, _, _, a, b, u⟩ := derivative_bound hr hm p k w
  exact summable_of_geometric em C hr.le a.le b (Eventual.all u)

include em C in
theorem original_converges (hr : 0 < r) (h : InteriorRadius (formalDeriv A) r) :
    Summable (fun n => A n * powers r n) := by
  obtain ⟨M, q, hm, p, k, w⟩ := radial_bound hr.le h
  obtain ⟨s, u, v⟩ := between_el k
  have ps := lt_of_le_of_lt p u
  apply summable_of_geometric em C hr.le ps.le v (M := M * r * recip s (ne_of_gt ps))
  refine ⟨1, ?_⟩
  rintro (_|n) hn
  · exact (Nat.not_succ_le_zero _ hn).elim
  rw [power_step r, power_step s, ← times_assoc, ← times_assoc, times_swap _ (powers s n),
    times_assoc (M*r), inv_times, times_one, times_swap M]
  apply mul_le_el _ hr.le
  have b : 1 ≤ num F (n+1) := (num_one F) ▸ ((num_le F 1 (n+1)).mp (Nat.succ_pos n))
  have l := mul_le_el b (mag_pos (A (n+1)))
  rw [one_times] at l
  have y := w n
  rw [formalDeriv, mag_mul, mag_of_nonneg (numeral_pos F n).le] at y
  exact le_trans (mul_le_el l (power_nn hr.le n)) (le_trans y (mul_left (power_le p u.le n) hm.le))

theorem zero_argument (A : RealSeq F) : Summable (fun n => A n * powers 0 n) := by
  have t := center_converges A 0
  change Summable (fun n => A n * powers (0-0) n) at t
  rwa [sub_same] at t

private theorem transport_interior
    (k : ∀ t, 0 < t → InteriorRadius A t → Summable (fun n => B n * powers t n))
    (h : InteriorRadius A r) : InteriorRadius B r := by
  rcases comparable 0 r with p | p
  · obtain ⟨t, a, b⟩ := inside_larger h
    exact ⟨t, lt_of_lt_of_le a (sides _).2, k t (lt_of_le_of_lt p a) b⟩
  obtain ⟨t, a, b⟩ := inside_larger h
  rcases comparable t 0 with q | q
  · exact ⟨0, lt_of_lt_of_le a (le_trans q (mag_pos _)), zero_argument _⟩
  obtain ⟨w, u, v⟩ := inside_larger b
  exact ⟨w, lt_of_lt_of_le (lt_trans a u) (sides _).2, k w (lt_of_le_of_lt q u) v⟩

include em C in
theorem derivative_interior :
    InteriorRadius (formalDeriv A) r ↔ InteriorRadius A r :=
  ⟨transport_interior (fun _ => original_converges em C),
    transport_interior (fun _ => derivative_converges em C)⟩

include em C in
theorem same_finite_radius :
    FiniteRadius (formalDeriv A) r ↔ FiniteRadius A r := by
  constructor
  · rintro ⟨h, k⟩
    exact ⟨fun z hz => le_of_no_lt em fun t => (derivative_interior em C (A := A) (r := r)).mpr
      ⟨z,t,hz⟩ |>.elim fun w u => not_lt_of_ge (h _ u.2) u.1,
      fun _ t => (derivative_interior em C).mp (k _ t)⟩
  · rintro ⟨h, k⟩
    exact ⟨fun z hz => le_of_no_lt em fun t => (derivative_interior em C (A := A) (r := r)).mp
      ⟨z,t,hz⟩ |>.elim fun w u => not_lt_of_ge (h _ u.2) u.1,
      fun _ t => (derivative_interior em C).mpr (k _ t)⟩

include em C in
theorem same_infinite_radius :
    InfiniteRadius (formalDeriv A) ↔ InfiniteRadius A :=
  forall_congr' fun _ => derivative_interior em C

include em C in
/-- Se mayoran los términos sobre un radio intermedio positivo. Así la razón
geométrica sigue siendo estrictamente positiva incluso para el cerrado de radio cero. -/
theorem derivative_error (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) (sub : D ⊆ convergence (formalDeriv A) c) :
    ∃ B s : El F, 0 < B ∧ 0 < s ∧ ∃ hs : s < 1,
      (∀ n p, mag (terms (formalDeriv A) c D n p) ≤ B * powers s n) ∧
      ∀ N p, mag (restrictFun (powerSum em (formalDeriv A) c) sub p -
        partialSums (terms (formalDeriv A) c D) N p) ≤
        B * powers s (N+1) * recip (1-s) (ne_of_gt ((sub_pos_iff _ _).mpr hs)) := by
  obtain ⟨t, ht, u⟩ := inside_larger h
  have pt := lt_of_le_of_lt hr ht
  obtain ⟨_, _, hm, p, k, w⟩ := radial_bound pt.le u
  obtain ⟨B, s, hb, ps, hs, v⟩ := derivative_bound pt hm p k w
  have b := power_bound_on v (fun x : Point D => le_trans (hd x) ht.le)
  refine ⟨B, s, hb, ps, hs, b, fun n x => ?_⟩
  rw [← geo_error B s hs]
  exact series_remainder em b (scaled_geo_sums em C B ps.le hs)
    (radial_sum em C hr ((derivative_interior em C).mpr h) hd sub).pointwise n x

end

end TratadoAnalisis.Chapter24
