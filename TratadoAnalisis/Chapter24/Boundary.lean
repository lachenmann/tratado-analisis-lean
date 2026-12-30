import TratadoAnalisis.Chapter24.RadiusExamples
import TratadoAnalisis.Chapter14.Boundary
import TratadoAnalisis.Chapter14.Remainders

/-! §24.3. Extremos y plantillas de radio prescrito. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B : RealSeq F} {c r x y t L : El F}

theorem right_offset (c r : El F) : c+r-c = r := by
  apply plus_cancel (z := c)
  rw [minus_plus,plus_comm]

theorem left_offset (c r : El F) : c-r-c = -r := by
  apply plus_cancel (z := c)
  rw [minus_plus,plus_comm (-r)]
  rfl

theorem right_term (A : RealSeq F) (c r : El F) :
    term A c (c+r) = fun n => A n * powers r n := by
  unfold term
  rw [right_offset]

theorem left_term (A : RealSeq F) (c r : El F) :
    term A c (c-r) = alternate (term A c (c+r)) := by
  rw [right_term]
  unfold term
  rw [left_offset]
  funext n
  have e : -r = (-1)*r := by rw [neg_times,one_times]
  rw [e,power_mul,alternate,← times_assoc,times_comm (A n),times_assoc]

theorem mag_alternate (B : RealSeq F) : magnitudes (alternate B) = magnitudes B := by
  funext n
  change mag (powers (-1) n * B n) = mag (B n)
  rw [mag_mul,power_mag,mag_neg,mag_one,power_one,one_times]

theorem endpoint_absolute (A : RealSeq F) (c r : El F) :
    Absolute (term A c (c-r)) ↔ Absolute (term A c (c+r)) := by
  rw [left_term,Absolute,mag_alternate]
  rfl

theorem endpoint_conditional
    (h : Conditional (term A c (c-r)) ∨ Conditional (term A c (c+r))) :
    ¬ Absolute (term A c (c-r)) ∧ ¬ Absolute (term A c (c+r)) := by
  rw [endpoint_absolute]
  rcases h with h|h
  · have k := mt (endpoint_absolute A c r).mpr h.2
    exact ⟨k,k⟩
  exact ⟨h.2,h.2⟩

def radial (hr : 0 < r) (B : RealSeq F) : RealSeq F :=
  fun n => B n * powers (recip r (ne_of_gt hr)) n

theorem radial_right (hr : 0 < r) (B : RealSeq F) (c : El F) :
    term (radial hr B) c (c+r) = B := by
  rw [right_term]
  funext n
  rw [radial,times_assoc,← power_mul,inv_times,power_one,times_one]

theorem radial_left (hr : 0 < r) (B : RealSeq F) (c : El F) :
    term (radial hr B) c (c-r) = alternate B := by rw [left_term,radial_right]

theorem radial_mag (hr : 0 < r) (B : RealSeq F) (x : El F) (n : Nat) :
    mag (radial hr B n * powers x n) = mag (B n) * powers (mag x * recip r (ne_of_gt hr)) n := by
  rw [radial,mag_mul,mag_mul,power_mag,power_mag,mag_of_nonneg (recip_pos hr).le,
    times_assoc,← power_mul,times_comm (recip r _)]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem quadratic_lower (hq : 1 < x) :
    ∃ d : El F, 0 < d ∧ Eventual (fun n => d ≤ telescopic F n * powers x n) := by
  have p := lt_trans (pos_one F) hq
  have l : recip x (ne_of_gt p) < 1 := by
    apply (scale_lt _ _ p).mp
    rwa [inv_times,one_times]
  have k : EventuallyNonzero (telescopic F) :=
    Eventual.all fun i => ne_of_gt (telescopic_pos F i)
  obtain ⟨d,hd,h⟩ := ratio_lower em k (recip_pos p)
    (((telescopic_ratio_limit em C).above l).mono fun _ u => u.le)
  refine ⟨d,hd,h.mono fun n hn => ?_⟩
  have z := mul_le_el hn (power_nn p.le n)
  rwa [mag_of_nonneg (telescopic_pos F n).le,times_assoc,← power_mul,inv_times,power_one,
    times_one] at z

theorem quadratic_not_null (hq : 1 < x) :
    ¬ (fun n => telescopic F n * powers x n) ⟶ᵣ 0 := by
  intro h
  obtain ⟨d,hd,t⟩ := quadratic_lower em C hq
  obtain ⟨n,lo,hi⟩ := (t.and (h d hd)).witness
  rw [minus_zero] at hi
  exact not_lt_of_ge (le_trans lo (sides _).2) hi

theorem radial_radius (hr : 0 < r) (hi : ∀ n, mag (B n) ≤ 1)
    (lo : ∀ N, ∃ n ≥ N, telescopic F n ≤ mag (B n)) : FiniteRadius (radial hr B) r := by
  apply finite_radius_of_threshold hr
  · intro x hx
    let q := mag x * recip r (ne_of_gt hr)
    have hq : 0 ≤ q := product_nn (mag_pos x) (recip_pos hr).le
    have u : mag q < 1 := by
      rw [mag_of_nonneg hq,← scale_lt _ _ hr]
      unfold q
      rwa [div_cancel,one_times]
    apply absolute_summable em C
    apply domination em C _ ((geometric_iff em C).mpr u)
    apply Eventual.all
    intro n
    rw [radial_mag]
    have k := mul_le_el (hi n) (power_nn hq n)
    rwa [one_times] at k
  · intro x hx
    apply le_of_no_lt em
    intro lt
    let q := mag x * recip r (ne_of_gt hr)
    have hq : 1 < q := by
      apply (scale_lt _ _ hr).mp
      unfold q
      rwa [one_times,div_cancel]
    obtain ⟨d,hd,N,t⟩ := quadratic_lower em C hq
    obtain ⟨M,s⟩ := terms_zero hx d hd
    obtain ⟨n,h,v⟩ := lo (N+M)
    have z := s n (by omega)
    change mag (radial hr B n * powers x n - 0) < d at z
    rw [minus_zero,radial_mag] at z
    exact not_lt_of_ge (le_trans (t n (by omega))
      (mul_le_el v (power_nn (le_trans (pos_one F).le hq.le) n))) z

omit em C in
theorem harmonic_bounds (F : OrderedFieldData.{u}) (n : Nat) :
    telescopic F n ≤ radius F n ∧ radius F n ≤ 1 := by
  have k (i : Nat) : radius F i ≤ 1 := by
    have h := radius_falling F (Nat.zero_le i)
    rwa [harmonic_first] at h
  refine ⟨?_,k n⟩
  have m := mul_left (k (n+1)) (radius_pos F n).le
  rw [times_one] at m
  exact m

omit em C in
theorem alt_alt (B : RealSeq F) : alternate (alternate B) = B := by
  funext n
  rw [alternate,alternate,← times_assoc,← power_mul,neg_times,one_times,neg_neg_el,
    power_one,one_times]

theorem neither_endpoint (hr : 0 < r) (c : El F) :
    FiniteRadius (powers (recip r (ne_of_gt hr))) r ∧
    c-r ∉ convergence (powers (recip r (ne_of_gt hr))) c ∧
    c+r ∉ convergence (powers (recip r (ne_of_gt hr))) c := by
  refine ⟨prescribed_example em C hr,?_,?_⟩
  · intro h
    have t := (scaled_geometric em C hr (c-r-c)).mp h
    rw [left_offset,mag_neg,mag_of_nonneg hr.le] at t
    exact (lt_irrefl _) t
  · intro h
    have t := (scaled_geometric em C hr (c+r-c)).mp h
    rw [right_offset,mag_of_nonneg hr.le] at t
    exact (lt_irrefl _) t

theorem harmonic_radius (hr : 0 < r) (e : magnitudes B = radius F) :
    FiniteRadius (radial hr B) r := by
  have h (n : Nat) : mag (B n) = radius F n := congrFun e n
  apply radial_radius em C hr
  · intro n
    rw [h]
    exact (harmonic_bounds F n).2
  intro N
  exact ⟨N,le_rfl,by rw [h]; exact (harmonic_bounds F N).1⟩

theorem left_endpoint_only (hr : 0 < r) (c : El F) :
    FiniteRadius (radial hr (radius F)) r ∧
    Conditional (term (radial hr (radius F)) c (c-r)) ∧
    c+r ∉ convergence (radial hr (radius F)) c := by
  refine ⟨harmonic_radius em C hr (magnitudes_eq (fun n => (radius_pos F n).le)),?_,?_⟩
  · rw [radial_left]
    exact alternating_harmonic em C
  change ¬ Summable (term _ _ _)
  rw [radial_right]
  exact harmonic_diverges F

theorem right_endpoint_only (hr : 0 < r) (c : El F) :
    FiniteRadius (radial hr (alternate (radius F))) r ∧
    c-r ∉ convergence (radial hr (alternate (radius F))) c ∧
    Conditional (term (radial hr (alternate (radius F))) c (c+r)) := by
  refine ⟨harmonic_radius em C hr (alternate_mag (fun n => (radius_pos F n).le)),?_,?_⟩
  · change ¬ Summable (term _ _ _)
    rw [radial_left,alt_alt]
    exact harmonic_diverges F
  rw [radial_right]
  exact alternating_harmonic em C

theorem both_endpoints (hr : 0 < r) (c : El F) :
    FiniteRadius (radial hr (telescopic F)) r ∧
    Absolute (term (radial hr (telescopic F)) c (c-r)) ∧
    Absolute (term (radial hr (telescopic F)) c (c+r)) := by
  have k (n : Nat) := mag_of_nonneg (telescopic_pos F n).le
  have h : Absolute (term (radial hr (telescopic F)) c (c+r)) := by
    rw [radial_right,Absolute,magnitudes_eq (fun n => (telescopic_pos F n).le)]
    exact ⟨1,telescopic_sum em C⟩
  refine ⟨radial_radius em C hr ?_ ?_,(endpoint_absolute _ _ _).mpr h,h⟩
  · intro n
    rw [k]
    exact le_trans (harmonic_bounds F n).1 (harmonic_bounds F n).2
  exact fun N => ⟨N,le_rfl,le_of_eq (k N).symm⟩

def evenOnly (B : RealSeq F) : RealSeq F := fun n => if n%2 = 0 then B (n/2) else 0

omit em C in
theorem evenOnly_even (B : RealSeq F) (k : Nat) : evenOnly B (2*k) = B k := by
  rw [evenOnly,if_pos (by omega),show 2*k/2 = k by omega]

omit em C in
theorem evenOnly_odd (B : RealSeq F) (k : Nat) : evenOnly B (2*k+1) = 0 := by
  rw [evenOnly,if_neg (by omega)]

omit em C in
theorem evenOnly_alternate (B : RealSeq F) : alternate (evenOnly B) = evenOnly B := by
  funext n
  rcases show ∃ k, n = 2*k ∨ n = 2*k+1 from ⟨n/2,by omega⟩ with ⟨k,h|h⟩
  · rw [h,alternate_even]
  · rw [h,alternate,evenOnly_odd,times_zero]

omit em C in
theorem evenOnly_sums (B : RealSeq F) (k : Nat) :
    sums (evenOnly B) (2*k) = sums B k ∧ sums (evenOnly B) (2*k+1) = sums B k := by
  have e : (fun i => evenOnly B (2*i) + evenOnly B (2*i+1)) = B := by
    funext i
    rw [evenOnly_even,evenOnly_odd,plus_zero]
  have t := pair_sum (evenOnly B) k
  rw [e] at t
  refine ⟨?_,t⟩
  rwa [sums_step,evenOnly_odd,plus_zero] at t

omit em C in
theorem evenOnly_conditional (h : Conditional B) : Conditional (evenOnly B) := by
  obtain ⟨⟨z,hz⟩,d⟩ := h
  have t : sums B ⟶ᵣ z := hz
  refine ⟨⟨z,interlace (t.congr (Eventual.all fun k => (evenOnly_sums B k).1.symm))
      (t.congr (Eventual.all fun k => (evenOnly_sums B k).2.symm))⟩,?_⟩
  rintro ⟨x,hx⟩
  have e := reindex (f := fun k => 2*k+1) hx (fun k => by omega)
  have k : magnitudes (evenOnly B) = evenOnly (magnitudes B) := by
    funext n
    unfold Chapter14.magnitudes evenOnly
    split
    · rfl
    · exact mag_zero F
  rw [k] at e
  exact d ⟨x,e.congr (Eventual.all fun n => (evenOnly_sums _ n).2)⟩

theorem both_conditional (hr : 0 < r) (c : El F) :
    let D := radial hr (evenOnly (alternate (radius F)))
    FiniteRadius D r ∧ Conditional (term D c (c-r)) ∧ Conditional (term D c (c+r)) := by
  dsimp only
  have h := evenOnly_conditional (alternating_harmonic em C)
  rw [radial_left,radial_right,evenOnly_alternate]
  have m (i : Nat) : mag (alternate (radius F) i) = radius F i :=
    congrFun (alternate_mag (b := radius F) (fun n => (radius_pos F n).le)) i
  refine ⟨radial_radius em C hr ?_ ?_,h,h⟩
  · intro n
    rw [evenOnly]
    split
    · rw [m]
      exact (harmonic_bounds _ _).2
    · rw [mag_zero]
      exact (pos_one F).le
  intro N
  refine ⟨2*N,by omega,?_⟩
  rw [evenOnly_even,m]
  exact le_trans (harmonic_bounds F _).1 (radius_falling F (by omega))

omit em C in
theorem boundary_pair (hr : 0 < r) :
    mag (x-c) = r ↔ x = c-r ∨ x = c+r := by
  constructor
  · intro h
    rcases comparable c x with k|k
    · rw [mag_of_nonneg ((sub_nonneg_iff _ _).mpr k)] at h
      right
      rw [← h,plus_comm,minus_plus]
    rw [← mag_neg,opp_diff,mag_of_nonneg ((sub_nonneg_iff _ _).mpr k)] at h
    left
    apply plus_cancel (z := r)
    rw [minus_plus,← h,plus_comm,minus_plus]
  · rintro (e|e)
    · rw [e,left_offset,mag_neg,mag_of_nonneg hr.le]
    · rw [e,right_offset,mag_of_nonneg hr.le]

def endpointSet (A : RealSeq F) (c r : El F) : Set (El F) :=
  {x | (x = c-r ∨ x = c+r) ∧ x ∈ convergence A c}

theorem convergence_split (hr : 0 < r) (h : FiniteRadius A r) (c : El F) :
    convergence A c = Chapter15.segment (c-r) (c+r) ∪ endpointSet A c r := by
  apply Set.ext
  intro x
  rw [radius_domain em C h,error_lt,boundary_pair hr]
  rfl

omit C in
theorem endpoint_cases (A : RealSeq F) (c r : El F) :
    endpointSet A c r = ∅ ∨ endpointSet A c r = {c-r} ∨
      endpointSet A c r = {c+r} ∨ endpointSet A c r = {c-r,c+r} := by
  rcases em (c-r ∈ convergence A c) with l|l <;>
    rcases em (c+r ∈ convergence A c) with u|u
  · refine Or.inr (Or.inr (Or.inr (Set.ext fun x => ?_)))
    change ((_ ∨ _) ∧ _) ↔ x = c-r ∨ x = c+r
    exact ⟨And.left,fun v => ⟨v,v.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ u)⟩⟩
  · refine Or.inr (Or.inl (Set.ext fun x => ?_))
    constructor
    · rintro ⟨v|v,k⟩
      · exact v
      · exact (u (v ▸ k)).elim
    · rintro (e : x = c-r)
      exact ⟨Or.inl e,e.symm ▸ l⟩
  · refine Or.inr (Or.inr (Or.inl (Set.ext fun x => ?_)))
    constructor
    · rintro ⟨v|v,k⟩
      · exact (l (v ▸ k)).elim
      · exact v
    · rintro (e : x = c+r)
      exact ⟨Or.inr e,e.symm ▸ u⟩
  · refine Or.inl (Set.ext fun x => ?_)
    constructor
    · rintro ⟨v|v,k⟩
      · exact (l (v ▸ k)).elim
      · exact (u (v ▸ k)).elim
    · exact False.elim

theorem convergence_shapes (hr : 0 < r) (h : FiniteRadius A r) (c : El F) :
    let I := Chapter15.segment (c-r) (c+r)
    convergence A c = I ∨ convergence A c = I ∪ {c-r} ∨
      convergence A c = I ∪ {c+r} ∨ convergence A c = I ∪ {c-r,c+r} := by
  dsimp only
  rw [convergence_split em C hr h c]
  rcases endpoint_cases em A c r with e|e|e|e
  · exact Or.inl (by rw [e,Set.union_empty])
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (Or.inl (by rw [e])))
  · exact Or.inr (Or.inr (Or.inr (by rw [e])))

end

end TratadoAnalisis.Chapter24
