import TratadoAnalisis.Chapter24.Monomials
import TratadoAnalisis.Chapter21.Continuity
import TratadoAnalisis.Chapter22.Newton

/-! §24.6.1–2. Integración de los monomios y de la serie en intervalos interiores. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

open Chapter21 Chapter22

def primitiveTerm (A : RealSeq F) (c x : El F) : RealSeq F :=
  fun n => A n * radius F n * powers (x-c) (n+1)

def integrated (A : RealSeq F) (c a b : El F) : RealSeq F :=
  fun n => A n * radius F n * (powers (b-c) (n+1) - powers (a-c) (n+1))

def primitiveTerms (A : RealSeq F) (c : El F) (D : Set (El F)) : FunSeq D :=
  fun n x => primitiveTerm A c x.val n

theorem primitive_cont (A : RealSeq F) (c : El F) (D : Set (El F)) (n : Nat) :
    Cont (primitiveTerms A c D n) :=
  (shift_cont D c (n+1)).scale (A n * radius F n)

theorem primitive_deriv (em : ∀ p : Prop, p ∨ ¬p) (A : RealSeq F) (c : El F)
    (n : Nat) (p : Point D) (hp : p.val ∈ derived D) :
    Deriv (primitiveTerms A c D n) p (term A c p.val n) := by
  have t := (shift_deriv em c n hp).scale em (A n * radius F n)
  rw [← times_assoc, radius, div_cancel] at t
  exact t

theorem interval_radius (ha : mag (a-c) ≤ r) (hb : mag (b-c) ≤ r) (p : Point (closedSegment a b)) :
    mag (p.val-c) ≤ r := by
  obtain ⟨l, _⟩ := (mag_le _ _).mp ha
  obtain ⟨_, u⟩ := (mag_le _ _).mp hb
  exact (mag_le _ _).mpr ⟨le_trans l (diff_mono p.property.1 le_rfl),
    le_trans (diff_mono p.property.2 le_rfl) u⟩

theorem radius_pair (ha : InteriorRadius A (mag (a-c))) (hb : InteriorRadius A (mag (b-c))) :
    ∃ r, 0 ≤ r ∧ InteriorRadius A r ∧ ∀ p : Point (closedSegment a b), mag (p.val-c) ≤ r := by
  rcases comparable (mag (a-c)) (mag (b-c)) with k | k
  · exact ⟨_, mag_pos _, hb, interval_radius k le_rfl⟩
  · exact ⟨_, mag_pos _, ha, interval_radius le_rfl k⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem monomial_integral (A : RealSeq F) (c : El F) (hab : a ≤ b) (n : Nat) :
    HasIntegral (terms A c (closedSegment a b) n) a b (integrated A c a b n) := by
  have k := integrable_cont em C hab (Set.Subset.refl _) (centered_cont A c _ n)
  have t := newton_leibniz em C k (primitive_cont A c _ n)
    (fun p hp => primitive_deriv em A c n p (segment_acc hp)) hab
  rw [integrated, times_minus]
  exact t

theorem power_integral (hab : a ≤ b) (ha : InteriorRadius A (mag (a-c)))
    (hb : InteriorRadius A (mag (b-c))) {f : RFun (closedSegment a b)}
    (hf : ∀ p, SumsTo (term A c p.val) (f p)) :
    Absolute (integrated A c a b) ∧ ∃ L, HasIntegral f a b L ∧ SumsTo (integrated A c a b) L := by
  obtain ⟨r, hr, h, hd⟩ := radius_pair ha hb
  obtain ⟨M, q, hm, p, t, k⟩ := radial_bound hr h
  have hs : Summable (constant M * powers q) := ⟨_, scaled_geo_sums em C M p t⟩
  have ht := monomial_integral em C A c hab
  have w := power_bound_on k hd
  constructor
  · apply domination em C _ (scale_series hs (b-a))
    apply Eventual.all
    intro n
    have v := (ht n).bounds em (m := -(M*powers q n)) (n := M*powers q n)
      (fun x _ => (mag_le _ _).mp (w n x))
    rw [neg_times, times_comm (M*powers q n)] at v
    exact (mag_le _ _).mpr v
  · have hu : UniformLimit (partialSums (terms A c (closedSegment a b))) f := by
      obtain ⟨g, hg⟩ := (radial_uniform em C hr h hd).2
      exact hg.pointwise.unique em (show Pointwise _ f from hf) ▸ hg
    have v := integrate_partial ht
    obtain ⟨L, u⟩ := hu.integrable em C (fun n => ⟨_, v n⟩)
    exact ⟨L, u, integral_limit em hu v u⟩

theorem integral_tail (hr : 0 ≤ r) (h : InteriorRadius A r)
    (hd : ∀ p : Point (closedSegment a b), mag (p.val-c) ≤ r)
    (sub : closedSegment a b ⊆ convergence A c) {L : El F}
    (hf : HasIntegral (restrictFun (powerSum em A c) sub) a b L) :
    ∃ M q : El F, 0 < M ∧ 0 ≤ q ∧ ∃ hq : q < 1, ∀ N,
      mag (L - sums (integrated A c a b) N) ≤
        (b-a) * (M * powers q (N+1) * recip (1-q) (ne_of_gt ((sub_pos_iff _ _).mpr hq))) := by
  obtain ⟨M, q, hm, p, t, _, e⟩ := radial_error em C hr h hd sub
  refine ⟨M, q, hm, p, t, fun N => ?_⟩
  rw [times_comm (b-a)]
  exact integral_error em hf (integrate_partial (monomial_integral em C A c hf.order) N) (e N)

end

end TratadoAnalisis.Chapter24
