import TratadoAnalisis.Chapter24.Analytic

/-! §24.9.5. El crecimiento factorial de las derivadas implica una cota geométrica uniforme de los restos. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {f : FunSeq D} {p : Point D}

def GrowthBound (f : FunSeq D) (p : Point D) (d M a : El F) :=
  ∀ k : Nat, ∀ x : Point D, x.val ∈ closedSegment (p.val-d) (p.val+d) →
    mag (f (k+1) x) ≤ M * facReal F (k+1) * powers a (k+1)

theorem radial_closed {x : El F} (h : mag (x-c) ≤ d) :
    x ∈ closedSegment (c-d) (c+d) := by
  obtain ⟨l, r⟩ := (mag_le _ _).mp h
  have t := (translate _ _ c).mpr l
  rw [minus_plus, plus_comm] at t
  rw [sub_le_iff, plus_comm] at r
  exact ⟨t, r⟩

theorem growth_radius (hd : 0 < d) (ha : 0 < a) :
    ∃ r : Rad F, r.val ≤ d ∧ a * r.val ≤ half 1 := by
  let s : Rad F := ⟨_, half_pos hd⟩
  let v : Rad F := ⟨_, mul_pos_el (half_pos (pos_one F)) (recip_pos ha)⟩
  obtain ⟨r, k, t⟩ := common_radius s v
  have l := mul_left t ha.le
  change a * r.val ≤ a * (half 1 * recip a (ne_of_gt ha)) at l
  rw [times_comm a (half 1 * recip a (ne_of_gt ha)), div_cancel] at l
  exact ⟨r, le_trans k (half_lt hd).le, l⟩

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em

theorem smooth_finite (hf : SmoothChain f) (sub : closedSegment a b ⊆ D) (n : Nat) :
    DiffChain (restrictSeq f sub) n :=
  ⟨fun k _ => Cont.restrict (fun p => (hf k p).cont em) sub,
    fun k _ p hp => (hf k ⟨_, sub p.property⟩).restrict sub p.property (segment_acc hp)⟩

include C

theorem growth_estimate (hf : SmoothChain f) (hd : 0 < d) (hM : 0 < M) (ha : 0 < a)
    (sub : closedSegment (p.val-d) (p.val+d) ⊆ D) (hb : GrowthBound f p d M a)
    (x : Point D) (hx : x.val ∈ closedSegment (p.val-d) (p.val+d)) (n : Nat) :
    mag (errors f p n x) ≤ M * powers (a * mag (x.val-p.val)) (n+1) := by
  let E := closedSegment (p.val-d) (p.val+d)
  let g := restrictSeq f sub
  let q : Point E := ⟨p.val, (sub_small _ hd).le, (lt_plus _ hd).le⟩
  let y : Point E := ⟨_, hx⟩
  have dt (z : Point E) (hz : z.val ∈ Chapter15.segment (p.val-d) (p.val+d)) :
      Deriv (g n) z (g (n+1) z) :=
    (hf n ⟨_, sub z.property⟩).restrict sub z.property (segment_acc hz)
  have h : InteriorDiff (g n) := fun z hz => ⟨_, dt z hz⟩
  have m := mul_pos_el (mul_pos_el hM (fac_positive F (n+1))) (power_pos ha (n+1))
  have b : AllDeriv (g n) (fun t => mag t ≤ M * facReal F (n+1) * powers a (n+1)) := by
    intro z hz t ht
    rw [ht.unique em (dt z hz)]
    exact hb n ⟨_, sub z.property⟩ z.property
  have k := taylor_bound em C (smooth_finite em hf sub n) h m.le b q y
  rw [times_swap (M * facReal F (n+1)), times_swap M,
    times_assoc M (invFac F (n+1)), invFac_cancel, times_one] at k
  rw [power_mul, ← times_assoc]
  exact k

theorem geometric_errors (hf : SmoothChain f) (hd : 0 < d) (hM : 0 < M) (ha : 0 < a)
    (sub : closedSegment (p.val-d) (p.val+d) ⊆ D) (hb : GrowthBound f p d M a)
    (hr : L ≤ d) (k : a * L ≤ half 1)
    (x : Point D) (hx : mag (x.val-p.val) ≤ L) (n : Nat) :
    mag (errors f p n x) ≤ M * powers (half 1) (n+1) := by
  have t := mul_left (mag_pos (x.val-p.val)) ha.le
  rw [times_zero] at t
  exact le_trans (growth_estimate em C hf hd hM ha sub hb x (radial_closed (le_trans hx hr)) n)
    (mul_left (power_le t (le_trans (mul_left hx ha.le) k) (n+1)) hM.le)

theorem growth_uniform (hf : SmoothChain f) (hd : 0 < d) (hM : 0 < M) (ha : 0 < a)
    (sub : closedSegment (p.val-d) (p.val+d) ⊆ D) (hb : GrowthBound f p d M a)
    (hr : L ≤ d) (k : a * L ≤ half 1)
    (j : E ⊆ D) (l : ∀ x ∈ E, mag (x-p.val) ≤ L) :
    UniformLimit (restrictSeq (errors f p) j) (constFun E 0) := by
  have hz := powers_zero em C (x := half (1 : El F))
    (by rw [mag_of_nonneg (half_pos (pos_one F)).le]; exact half_lt (pos_one F))
  have z := hz.const_mul M
  rw [times_zero] at z
  intro ε e
  obtain ⟨N, t⟩ := z.below e
  refine ⟨N, fun n hn x => ?_⟩
  change mag (errors f p n ⟨_, j x.property⟩ - 0) < ε
  rw [minus_zero]
  exact lt_of_le_of_lt (geometric_errors em C hf hd hM ha sub hb hr k _
    (l _ x.property) n) (t (n+1) (Nat.le.step hn))

theorem analytic_of_growth (hf : SmoothChain f) (hd : 0 < d) (hM : 0 < M) (ha : 0 < a)
    (sub : closedSegment (p.val-d) (p.val+d) ⊆ D) (hb : GrowthBound f p d M a) :
    AnalyticAt (f 0) p := by
  obtain ⟨r, hr, k⟩ := growth_radius hd ha
  have j : ball p.val r ⊆ D := fun _ t => sub (radial_closed (lt_of_lt_of_le t hr).le)
  have t := growth_uniform em C hf hd hM ha sub hb hr k j
    (fun x b => (show mag (x-p.val) < r.val from b).le)
  exact (analytic_iff em C hf p).mpr ⟨r, j, fun _ b => t.pointwise ⟨_, b⟩⟩

end

end TratadoAnalisis.Chapter24
