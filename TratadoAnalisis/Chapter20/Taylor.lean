import TratadoAnalisis.Chapter20.TaylorPieces

/-! §20.8.7. Rolle iterado entre el centro y un segundo cero. El orden de los extremos es libre. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {f : Nat → RFun (closedSegment a b)} {n : Nat}
variable {p q r s : Point (closedSegment a b)}

theorem strict_interior (h : StrictBetween p.val q.val r.val) :
    r.val ∈ Chapter15.segment a b := by
  rcases h with l | l
  · exact sub_segment (u := p) (v := q) l
  · exact sub_segment (u := q) (v := p) l

theorem strict_nest (h : StrictBetween a b c) (k : StrictBetween a c d) :
    StrictBetween a b d := by
  rcases h with u | u <;> rcases k with v | v
  · exact Or.inl ⟨v.1, lt_trans v.2 u.2⟩
  · exact False.elim (lt_asymm u.1 (lt_trans v.1 v.2))
  · exact False.elim (lt_asymm u.2 (lt_trans v.1 v.2))
  · exact Or.inr ⟨lt_trans u.1 v.1, v.2⟩

def auxiliary (g : Nat → RFun D) (p : Point D) (n : Nat) (K : El F) :=
  subFun (g 0) (addFun (taylorPiece D g p n) (scaleFun K (dividedPower D p.val (n+1))))

theorem auxiliary_center (g : Nat → RFun D) (p : Point D) (n : Nat) (K : El F) :
    auxiliary g p n K p = 0 := by
  change g 0 p - (taylorPiece D g p n p + K * dividedPower D p.val (n+1) p) = 0
  rw [taylor_center, divided_power_center, times_zero, plus_zero, sub_same]

theorem auxiliary_cont (h : DiffChain f n) (p : Point (closedSegment a b)) (K : El F) :
    Cont (auxiliary f p n K) :=
  (h.cont 0 (Nat.zero_le _)).sub ((piece_cont f p _ n).add
    (((shift_cont _ p.val (n+1)).scale _).scale K))

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em

theorem auxiliary_first {K : El F} (hd : Deriv (f 0) r d) :
    Deriv (auxiliary f p 0 K) r (d - K) := by
  have t := (divided_power_deriv em p.val 0 hd.acc).scale em K
  have e : dividedPower (closedSegment a b) p.val 0 r = 1 := by
    change invFac F 0 * powers _ 0 = 1
    rw [power_zero, invFac_zero, times_one]
  rw [e, times_one] at t
  have k := hd.sub em ((deriv_const r hd.acc (f 0 p)).add em t)
  rw [zero_plus] at k
  unfold auxiliary
  rw [piece_zero]
  exact k

theorem auxiliary_next (h : DiffChain f (n+1)) (p : Point (closedSegment a b)) (K : El F)
    (hr : r.val ∈ Chapter15.segment a b) :
    Deriv (auxiliary f p (n+1) K) r (auxiliary (nextChain f) p n K r) :=
  (h.step 0 (Nat.succ_pos n) r hr).sub em
    ((piece_deriv f p em n (segment_acc hr)).add em
      ((divided_power_deriv em p.val (n+1) (segment_acc hr)).scale em K))

include C

theorem rolle_between {g : RFun (closedSegment a b)} (hc : Cont g) (hd : InteriorDiff g)
    (ne : q.val ≠ p.val) (e : g p = g q) :
    ∃ r : Point (closedSegment a b), StrictBetween p.val q.val r.val ∧ Deriv g r 0 := by
  rcases comparable p.val q.val with l | l
  · obtain ⟨r, hr, k⟩ := rolle_sub em C (lt_of_le_of_ne l ne.symm) (sub_closed p q)
      (fun z _ => hc z) (fun z hz => hd z (sub_segment hz)) e
    exact ⟨r, Or.inl hr, k⟩
  · obtain ⟨r, hr, k⟩ := rolle_sub em C (lt_of_le_of_ne l ne) (sub_closed q p)
      (fun z _ => hc z) (fun z hz => hd z (sub_segment hz)) e.symm
    exact ⟨r, Or.inr hr, k⟩

theorem iterated_rolle (h : DiffChain f n) (hd : InteriorDiff (f n))
    (ne : q.val ≠ p.val) {K : El F} (e : auxiliary f p n K q = 0) :
    ∃ r : Point (closedSegment a b), StrictBetween p.val q.val r.val ∧ Deriv (f n) r K := by
  induction n generalizing f q with
  | zero =>
    have k : InteriorDiff (auxiliary f p 0 K) := by
      intro r hr
      obtain ⟨t, t'⟩ := hd r hr
      exact ⟨_, auxiliary_first em t'⟩
    obtain ⟨r, hr, z⟩ := rolle_between em C (auxiliary_cont h p K) k ne
      ((auxiliary_center f p 0 K).trans e.symm)
    obtain ⟨t, t'⟩ := hd r (strict_interior hr)
    have eq := diff_eq_zero ((auxiliary_first em t').unique em z)
    exact ⟨r, hr, eq ▸ t'⟩
  | succ n ih =>
    have k : InteriorDiff (auxiliary f p (n+1) K) :=
      fun _ hr => ⟨_, auxiliary_next em h p K hr⟩
    obtain ⟨r, hr, z⟩ := rolle_between em C (auxiliary_cont h p K) k ne
      ((auxiliary_center f p (n+1) K).trans e.symm)
    have eq := (auxiliary_next em h p K (strict_interior hr)).unique em z
    obtain ⟨s, hs, u⟩ := ih h.next hd (strict_between_bounds hr).2.1 eq
    exact ⟨s, strict_nest hr hs, u⟩

omit em C in
theorem divided_power_ne {x y : Point D} (ne : x.val ≠ y.val) (n : Nat) :
    dividedPower D y.val n x ≠ 0 := by
  have t := mul_pos_el (invFac_pos F n) (power_pos (dist_pos ne) n)
  intro e
  have k := congrArg mag e
  change mag (invFac F n * powers (x.val-y.val) n) = mag 0 at k
  rw [mag_mul, mag_of_nonneg (invFac_pos F n).le, power_mag, mag_zero] at k
  exact ne_of_gt t k

theorem taylor_lagrange (h : DiffChain f n) (hd : InteriorDiff (f n)) (ne : q.val ≠ p.val) :
    ∃ r : Point (closedSegment a b), StrictBetween p.val q.val r.val ∧
      ∃ t, Deriv (f n) r t ∧ f 0 q = taylorPiece _ f p n q +
        t * invFac F (n+1) * powers (q.val-p.val) (n+1) := by
  let P := taylorPiece _ f p n q
  let T := dividedPower _ p.val (n+1) q
  let K := (f 0 q - P) * recip T (divided_power_ne (y := p) ne (n+1))
  have ek : K * T = f 0 q - P := div_cancel _ _
  have eq : f 0 q = P + K * T := by rw [ek, plus_comm, minus_plus]
  have z : auxiliary f p n K q = 0 := by
    change f 0 q - (P + K * T) = 0
    rw [← eq, sub_same]
  obtain ⟨r, hr, t⟩ := iterated_rolle em C h hd ne z
  refine ⟨r, hr, K, t, ?_⟩
  rw [times_assoc]
  exact eq

end

end TratadoAnalisis.Chapter20
