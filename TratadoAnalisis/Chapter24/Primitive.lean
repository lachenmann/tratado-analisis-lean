import TratadoAnalisis.Chapter24.Integral

/-! §24.6.3–4. Serie de primitivas, normalización y unicidad en un intervalo interior. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

open Chapter18 Chapter21 Chapter22

variable {M q : El F} {f g : RFun D}

theorem primitive_bound (h : ∀ n, mag (A n) * powers r n ≤ M * powers q n)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) (n : Nat) (p : Point D) :
    mag (primitiveTerms A c D n p) ≤ (r*M)*powers q n := by
  have w : radius F n ≤ 1 := by
    apply (Chapter12.scale _ _ (numeral_pos F n)).mp
    rw [times_comm (radius F n), radius_cancel, one_times]
    exact (num_one F) ▸ (num_le F 1 (n+1)).mp (Nat.succ_pos n)
  have u := mul_le_el w (mag_pos (p.val-c))
  rw [one_times] at u
  have t := mul_left (le_trans u (hd p)) (mag_pos (terms A c D n p))
  change mag (A n * radius F n * powers (p.val-c) (n+1)) ≤ _
  rw [power_step, times_four, mag_mul, mag_mul (radius F n), mag_of_nonneg (radius_pos F n).le,
    times_assoc r, times_comm r]
  exact le_trans t (mul_le_el (power_bound_on h hd n p) (le_trans (mag_pos _) (hd p)))

theorem primitive_center (A : RealSeq F) (c : El F) : SumsTo (primitiveTerm A c c) 0 := by
  have e (n : Nat) : primitiveTerm A c c n = 0 := by
    rw [primitiveTerm, sub_same, power_zero_base, times_zero]
  have h := finite_sum (a := primitiveTerm A c c) (N := 0) (fun n _ => e n)
  rwa [sums_zero, e] at h

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem primitive_uniform (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r) :
    UniformAbsolute (primitiveTerms A c D) ∧ UniformSummable (primitiveTerms A c D) := by
  obtain ⟨M, q, hm, p, t, k⟩ := radial_bound hr h
  exact weierstrass_test em C (scaled_geo_nn (product_nn hr hm.le) p)
    ⟨_, scaled_geo_sums em C (r*M) p t⟩ (primitive_bound k hd)

theorem primitive_exists (h : ∀ x ∈ D, InteriorRadius A (mag (x-c))) :
    ∃! g : RFun D, ∀ p, SumsTo (primitiveTerm A c p.val) (g p) := by
  have t : PointwiseSummable (primitiveTerms A c D) := by
    apply (pointwise_series em).mpr
    intro p
    have u := (primitive_uniform em C (mag_pos _) (h _ p.property)
      (D := ({p.val} : Set (El F))) (c := c)
      (fun x => by rw [show x.val = p.val from x.property])).2
    exact (pointwise_series em).mp u.pointwise ⟨p.val, rfl⟩
  obtain ⟨g, k⟩ := t
  exact ⟨g, k, fun _ v => funext fun p => limit_unique em (v p) (k p)⟩

theorem primitive_tail (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point D, mag (p.val-c) ≤ r)
    (hg : ∀ p, SumsTo (primitiveTerm A c p.val) (g p)) :
    ∃ M q : El F, 0 < M ∧ 0 ≤ q ∧ ∃ hq : q < 1,
      (∀ n p, mag (terms A c D n p) ≤ M * powers q n) ∧
      ∀ N p, mag (g p - partialSums (primitiveTerms A c D) N p) ≤
        r * (M * powers q (N+1) * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr hq))) := by
  obtain ⟨M, q, hm, p, t, k⟩ := radial_bound hr h
  refine ⟨M, q, hm, p, t, power_bound_on k hd, fun N x => ?_⟩
  rw [← times_assoc, ← times_assoc, ← geo_error (r*M) q t]
  exact series_remainder em (primitive_bound k hd) (scaled_geo_sums em C (r*M) p t) hg N x

omit C in
theorem primitive_partial_deriv (A : RealSeq F) (c : El F) (p : Point D)
    (hp : p.val ∈ derived D) (n : Nat) :
    Deriv (partialSums (primitiveTerms A c D) n) p (partialSums (terms A c D) n p) := by
  induction n with
  | zero => exact primitive_deriv em A c 0 p hp
  | succ n ih => exact ih.add em (primitive_deriv em A c _ p hp)

theorem primitive_derivative (ho : OpenSet D) (h : ∀ x ∈ D, InteriorRadius A (mag (x-c)))
    (hf : ∀ p, SumsTo (term A c p.val) (f p))
    (hg : ∀ p, SumsTo (primitiveTerm A c p.val) (g p)) (p : Point D) :
    Deriv g p (f p) := by
  obtain ⟨r, hr, t, δ, sub, k⟩ := local_segment (p := p) ho (h _ p.property)
  let E := closedSegment (p.val-δ.val) (p.val+δ.val)
  let V := Chapter15.segment (p.val-δ.val) (p.val+δ.val)
  have iv : V ⊆ D := Set.Subset.trans segment_sub sub
  have hx : p.val ∈ V := mem_ball.mp (center p.val δ)
  apply restrict_deriv_back sub (segment_sub hx) δ (fun _ hz => segment_sub (mem_ball.mp hz))
  have u : UniformLimit (partialSums (primitiveTerms A c E)) (restrictFun g sub) := by
    obtain ⟨_, hz⟩ := (primitive_uniform em C hr t (fun x : Point E => k _ x.property)).2
    exact hz.pointwise.unique em (show Pointwise _ (restrictFun g sub)
      from fun x => hg ⟨_, sub x.property⟩) ▸ hz
  have v : UniformLimit (partialSums (terms A c V)) (restrictFun f iv) := by
    obtain ⟨_, hz⟩ := (radial_uniform em C hr t (fun x : Point V => k _ (segment_sub x.property))).2
    exact hz.pointwise.unique em (show Pointwise _ (restrictFun f iv)
      from fun x => hf ⟨_, iv x.property⟩) ▸ hz
  have td : DerivativeSeq (partialSums (primitiveTerms A c E)) (partialSums (terms A c V)) :=
    fun n y => primitive_partial_deriv em A c _ (segment_acc y.property) n
  exact (differentiate_limit em C (partial_cont (primitive_cont A c E)) td v u).2 ⟨_, hx⟩

theorem primitive_ordered (int : Interval D) (u v : Point D) (le : u.val ≤ v.val)
    (hf : Cont f) (hg : ∀ p, Deriv g p (f p)) :
    HasIntegral f u.val v.val (g v - g u) := by
  have sub := int _ u.property _ v.property le
  have h := integrable_cont em C le sub hf
  have k : Cont g := fun p => (hg p).cont em
  exact newton_leibniz em C h (k.restrict sub)
    (fun p hp => (hg ⟨_, sub p.property⟩).restrict sub p.property (segment_acc hp)) le

theorem normalized_integrals (int : Interval D) (p : Point D) (hf : Cont f)
    (hg : ∀ x, Deriv g x (f x)) (z : g p = 0) (x : Point D) :
    (p.val ≤ x.val → HasIntegral f p.val x.val (g x)) ∧
    (x.val ≤ p.val → HasIntegral f x.val p.val (-g x)) := by
  constructor
  · intro le
    have t := primitive_ordered em C int p x le hf hg
    rwa [z, minus_zero] at t
  · intro le
    have t := primitive_ordered em C int x p le hf hg
    rw [z] at t
    exact (zero_plus (-g x)) ▸ t

theorem normalized_unique {u : RFun D} (int : Interval D) (p : Point D) (hf : Cont f)
    (hg : ∀ x, Deriv g x (f x)) (hu : ∀ x, Deriv u x (f x)) (z : g p = 0) (w : u p = 0) :
    g = u := by
  funext x
  have a := normalized_integrals em C int p hf hg z x
  have b := normalized_integrals em C int p hf hu w x
  rcases comparable p.val x.val with k | k
  · exact (a.1 k).unique em (b.1 k)
  have e := congrArg (fun y => -y) ((a.2 k).unique em (b.2 k))
  rwa [neg_neg_el, neg_neg_el] at e

end

end TratadoAnalisis.Chapter24
