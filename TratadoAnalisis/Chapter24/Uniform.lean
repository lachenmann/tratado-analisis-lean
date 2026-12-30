import TratadoAnalisis.Chapter24.Core
import TratadoAnalisis.Chapter24.Smooth
import TratadoAnalisis.Chapter23.Majorant

/-! §24.5. Una misma progresión geométrica domina todos los términos en el cerrado interior. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

variable {M q : El F}

theorem inside_smaller (h : InteriorRadius A t) (k : r ≤ t) : InteriorRadius A r := by
  obtain ⟨w, hw, s⟩ := h
  exact ⟨w, lt_of_le_of_lt k hw, s⟩

theorem inside_larger (h : InteriorRadius A r) : ∃ t, r < t ∧ InteriorRadius A t := by
  obtain ⟨w, hw, s⟩ := h
  obtain ⟨t, ht, k⟩ := between_el hw
  exact ⟨t, ht, w, k, s⟩

theorem radial_bound (hr : 0 ≤ r) (h : InteriorRadius A r) :
    ∃ M q : El F, 0 < M ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ n, mag (A n) * powers r n ≤ M * powers q n := by
  obtain ⟨w, hw, hs⟩ := h
  obtain ⟨K, p, k⟩ := bounded_iff.mp (terms_zero hs).bounded
  have u := lt_of_le_of_lt hr hw
  let q := r * recip (mag w) (ne_of_gt u)
  have pq : 0 ≤ q := product_nn hr (recip_pos u).le
  have eq : q * mag w = r := div_cancel _ _
  have tq : q < 1 := (scale_lt _ _ u).mp (by rw [eq, one_times]; exact hw)
  refine ⟨K+1, q, (enlarged p).property, pq, tq, fun n => ?_⟩
  have z : mag (A n) * powers (mag w) n ≤ K := by
    rw [← power_mag, ← mag_mul]
    exact k n
  rw [← eq, power_mul, times_comm (powers q n), ← times_assoc]
  exact mul_le_el (le_trans z (lt_plus K (pos_one F)).le) (power_nn pq n)

theorem power_bound_on (h : ∀ n, mag (A n) * powers r n ≤ M * powers q n)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) (n : Nat) (p : Point D) :
    mag (terms A c D n p) ≤ M * powers q n := by
  change mag (A n * powers (p.val-c) n) ≤ _
  rw [mag_mul, power_mag]
  exact le_trans (mul_left (power_le (mag_pos _) (hd p) n) (mag_pos _)) (h n)

theorem centered_cont (A : RealSeq F) (c : El F) (D : Set (El F)) (n : Nat) :
    Cont (terms A c D n) := (shift_cont D c n).scale (A n)

theorem scaled_geo_nn (hm : 0 ≤ M) (hq : 0 ≤ q) : Nonneg (constant M * powers q) :=
  fun n => product_nn hm (power_nn hq n)

theorem geo_error (M q : El F) (hq : q < 1) (N : Nat) :
    M * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr hq)) - sums (constant M * powers q) N =
    M * powers q (N+1) * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr hq)) := by
  rw [sums_scale]
  change M * _ - M * sums (powers q) N = _
  apply times_cancel (ne_of_gt ((sub_pos_iff _ _).mpr hq))
  rw [times_comm, times_minus, times_comm (1-q), div_cancel, div_cancel,
    times_comm (1-q), times_assoc M (sums _ _), times_comm (sums _ _),
    geometric_identity, times_minus, times_one]
  apply plus_cancel (z := M - M * powers q (N+1))
  rw [minus_plus, plus_comm (M * powers q (N+1)), minus_plus]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem scaled_geo_sums (M : El F) (p : 0 ≤ q) (h : q < 1) :
    SumsTo (constant M * powers q) (M * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr h))) :=
  scale_sums (geometric_sum em C (show mag q < 1 by rwa [mag_of_nonneg p])) M

include em C in
theorem radial_uniform (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) :
    UniformAbsolute (terms A c D) ∧ UniformSummable (terms A c D) := by
  obtain ⟨M, q, hm, p, t, k⟩ := radial_bound hr h
  exact weierstrass_test em C (scaled_geo_nn hm.le p)
    ⟨_, scaled_geo_sums em C M p t⟩ (power_bound_on k hd)

include em C in
theorem radial_convergence (h : ∀ x ∈ D, InteriorRadius A (mag (x-c))) :
    D ⊆ convergence A c := by
  intro x hx
  have t := (radial_uniform em C (mag_pos _) (h x hx) (D := ({x} : Set (El F))) (c := c)
    (fun p => by rw [show p.val = x from p.property])).2
  exact (pointwise_series em).mp t.pointwise ⟨x, rfl⟩

include em C in
theorem radial_sum (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) (sub : D ⊆ convergence A c) :
    UniformLimit (partialSums (terms A c D)) (restrictFun (powerSum em A c) sub) := by
  obtain ⟨f, k⟩ := (radial_uniform em C hr h hd).2
  have e : Pointwise (partialSums (terms A c D)) (restrictFun (powerSum em A c) sub) :=
    fun p => powerSum_spec em A c ⟨_, sub p.property⟩
  exact k.pointwise.unique em e ▸ k

include em C in
theorem radial_error (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) (sub : D ⊆ convergence A c) :
    ∃ M q : El F, 0 < M ∧ 0 ≤ q ∧ ∃ hq : q < 1,
      (∀ n p, mag (terms A c D n p) ≤ M * powers q n) ∧
      ∀ N p, mag (restrictFun (powerSum em A c) sub p - partialSums (terms A c D) N p) ≤
        M * powers q (N+1) * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr hq)) := by
  obtain ⟨M, q, hm, p, t, k⟩ := radial_bound hr h
  refine ⟨M, q, hm, p, t, power_bound_on k hd, fun n x => ?_⟩
  rw [← geo_error M q t]
  exact series_remainder em (power_bound_on k hd) (scaled_geo_sums em C M p t)
    (radial_sum em C hr h hd sub).pointwise n x

theorem radial_segment (p : Point (closedSegment (c-r) (c+r))) : mag (p.val-c) ≤ r := by
  apply (mag_le _ _).mpr
  constructor
  · apply (translate _ _ c).mp
    rw [minus_plus, plus_comm]
    exact p.property.1
  · rw [sub_le_iff, plus_comm r c]
    exact p.property.2

include em C in
theorem interior_cont (h : ∀ x ∈ D, InteriorRadius A (mag (x-c))) (sub : D ⊆ convergence A c) :
    Cont (restrictFun (powerSum em A c) sub) := by
  intro p
  obtain ⟨t, ht, k⟩ := inside_larger (h _ p.property)
  let r : Rad F := ⟨t, lt_of_le_of_lt (mag_pos _) ht⟩
  obtain ⟨δ, hδ⟩ := open_ball c r p.val ht
  have bound : ∀ x : Point (D ∩ ball p.val δ), mag (x.val-c) ≤ t :=
    fun x => (show mag (x.val-c) < t from hδ x.property.2).le
  apply local_uniform_contAt (s := partialSums (terms A c D)) δ
    (fun n => partial_cont (centered_cont A c D) n p)
  exact radial_sum em C r.property.le k bound (Set.Subset.trans Set.inter_subset_left sub)

end

end TratadoAnalisis.Chapter24
