import TratadoAnalisis.Chapter23.Examples
import TratadoAnalisis.Chapter23.Integration
import TratadoAnalisis.Chapter21.Continuity
import TratadoAnalisis.Chapter22.Newton

/-! §23.4.5. Triángulos de altura creciente, con masa unitaria y límite puntual nulo. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Chapter19 Chapter20 Chapter21 Chapter22

variable {a b r t : El F}

def positivePart (x : El F) := halfUnit F * (x + mag x)

theorem positive_yes (h : 0 ≤ t) : positivePart t = t := by
  rw [positivePart, mag_of_nonneg h, times_comm]
  exact half_pair _

theorem positive_no (h : t ≤ 0) : positivePart t = 0 := by
  have e : mag t = -t := El.ext
    (AbstractCompleteness.AbsoluteValue.absolute_of_nonpositive F.laws (opp_spec t) (mag_spec t) h)
  rw [positivePart, e, plus_neg, times_zero]

def tent (r : El F) : RFun (unitInterval F) :=
  fun p => positivePart (r - mag (p.val - r))

theorem tent_cont (r : El F) : Cont (tent r) := by
  have h := continuous_const (unitInterval F) r
  have k := h.sub (((continuous_inclusion _).sub h).absolute)
  exact (k.add k.absolute).scale _

theorem tent_left (p : Point (unitInterval F)) (h : p.val ≤ r) : tent r p = p.val := by
  have e : r - (r - p.val) = p.val := by
    apply plus_cancel (z := r - p.val)
    rw [minus_plus, plus_comm p.val, minus_plus]
  rw [tent, dist_symm, mag_of_nonneg ((sub_nonneg_iff _ _).mpr h), e, positive_yes p.property.1]

theorem tent_right (p : Point (unitInterval F)) (h : r ≤ p.val) :
    tent r p = positivePart (r+r-p.val) := by
  rw [tent, mag_of_nonneg ((sub_nonneg_iff _ _).mpr h)]
  change positivePart (r + -(p.val-r)) = _
  rw [opp_diff]
  change positivePart (r + (r + -p.val)) = _
  rw [← plus_assoc]
  rfl

theorem tent_zero (p : Point (unitInterval F)) (hr : 0 ≤ r) (h : r+r ≤ p.val) :
    tent r p = 0 := by
  rw [tent_right p (le_trans (add_bound _ hr) h)]
  apply positive_no
  rw [sub_le_iff, zero_plus]
  exact h

def tentSeq (F : OrderedFieldData.{u}) : FunSeq (unitInterval F) :=
  fun n => scaleFun (num F (n+2)*num F (n+2)) (tent (radius F (n+1)))

theorem tentSeq_cont (F : OrderedFieldData.{u}) (n : Nat) : Cont (tentSeq F n) :=
  (tent_cont _).scale _

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem tentSeq_pointwise : Pointwise (tentSeq F) (constFun _ 0) := by
  intro p
  apply (tends_constant 0).congr
  have z : (fun n => radius F (n+1)+radius F (n+1)) ⟶ᵣ 0 := by
    have h := next_limit (radius_zero em C)
    have k := h.add h
    rwa [zero_plus] at k
  rcases em (p.val = 0) with e | e
  · refine Eventual.all fun n => ?_
    have t : p.val ≤ radius F (n+1) := e.symm ▸ (radius_pos F (n+1)).le
    change 0 = _ * tent (radius F (n+1)) p
    rw [tent_left p t, e, times_zero]
  · apply (z.below (lt_of_le_of_ne p.property.1 (Ne.symm e))).mono
    intro n hn
    change 0 = _ * tent (radius F (n+1)) p
    rw [tent_zero p (radius_pos F (n+1)).le hn.le, times_zero]

theorem tent_area (h : 0 ≤ r) (k : r+r ≤ 1) : HasIntegral (tent r) 0 1 (r*r) := by
  have hr := add_bound r h
  have u := le_trans hr k
  have hl := integrable_cont em C h (seg_sub le_rfl u) (tent_cont r)
  have ht := integrable_cont em C hr (seg_sub h k) (tent_cont r)
  let l : RFun (closedSegment 0 r) := fun x => halfUnit F * (x.val*x.val)
  have x : HasIntegral (tent r) 0 r (halfUnit F * (r*r)) := by
    have lc : Cont l := ((continuous_inclusion _).mul (continuous_inclusion _)).scale _
    have z := newton_leibniz em C hl lc (fun p hp => by
      rw [tent_left _ p.property.2]
      have q := (deriv_square em p (segment_acc hp)).scale em (halfUnit F)
      rw [times_comm (halfUnit F) (p.val+p.val), show (p.val+p.val)*halfUnit F = _ from half_pair _] at q
      exact q) h
    change HasIntegral _ _ _ (halfUnit F * (r*r) - halfUnit F * (0*0)) at z
    rwa [zero_times, times_zero, minus_zero] at z
  let v := subFun (constFun (closedSegment r (r+r)) (r+r)) (inclusion _)
  let w : RFun (closedSegment r (r+r)) := fun p => -(halfUnit F * (v p*v p))
  have y : HasIntegral (tent r) r (r+r) (halfUnit F * (r*r)) := by
    have vc : Cont v := (continuous_const _ _).sub (continuous_inclusion _)
    have wc : Cont w := fun p => (((vc.mul vc).scale (halfUnit F)) p).neg
    have z := newton_leibniz em C ht wc (fun p hp => by
      rw [tent_right _ p.property.1, positive_yes ((sub_nonneg_iff _ _).mpr p.property.2)]
      have e := segment_acc hp
      have d : Deriv v p (0-1) := (deriv_const p e (r+r)).sub em (deriv_inclusion p e)
      have q := (((d.square em).scale em (halfUnit F)).neg em)
      have t : (0 : El F) - 1 = -1 := zero_plus _
      rw [t, times_neg, times_one, ← neg_sum_el, times_neg, neg_neg_el,
        times_comm (halfUnit F), show (v p+v p)*halfUnit F = _ from half_pair _] at q
      exact q) hr
    have e : r+r-r = r := by
      apply plus_cancel (z := r)
      rw [minus_plus]
    change HasIntegral _ _ _ (-(halfUnit F * (((r+r)-(r+r))*((r+r)-(r+r)))) -
      -(halfUnit F * ((r+r-r)*(r+r-r)))) at z
    rw [sub_same, zero_times, times_zero, e] at z
    change HasIntegral _ _ _ (-0 + - -(halfUnit F * (r*r))) at z
    rwa [neg_neg_el, show -(0 : El F) = 0 from (neg_eq (plus_zero (0 : El F))).symm, zero_plus] at z
  have z := exact_constant (f := tent r) (r := 0) k (seg_sub (le_trans h hr) le_rfl)
    (fun p hp => tent_zero p h hp.1)
  have q := (x.join y).join z
  rw [zero_times, plus_zero, times_comm (halfUnit F)] at q
  exact (twice_half (r*r)) ▸ q

theorem tentSeq_integral (n : Nat) : HasIntegral (tentSeq F n) 0 1 1 := by
  let r := radius F (n+1)
  let m := num F (n+2)
  have t : m * r = 1 := radius_cancel F (n+1)
  have p : r+r ≤ 1 := by
    apply (Chapter12.scale _ _ (numeral_pos F (n+1))).mp
    rw [plus_times, times_comm r, radius_cancel, one_times]
    have k := (num_le F (1+1) (n+2)).mp (by omega)
    rwa [num_add F 1 1, num_one] at k
  have q := (tent_area em C (radius_pos F (n+1)).le p).scale (m*m)
  rw [times_four, t, one_times] at q
  exact q

theorem integral_counterexample :
    Pointwise (tentSeq F) (constFun _ 0) ∧ (∀ n, Cont (tentSeq F n)) ∧
    (∀ n, HasIntegral (tentSeq F n) 0 1 1) ∧
    HasIntegral (constFun (unitInterval F) 0) 0 1 0 ∧ ¬ UniformLimit (tentSeq F) (constFun _ 0) := by
  have z := integral_constant (pos_one F).le (Set.Subset.refl _) 0
  rw [zero_times] at z
  refine ⟨tentSeq_pointwise em C, tentSeq_cont F, tentSeq_integral em C, z, fun h => ?_⟩
  exact ne_of_gt (pos_one F) (limit_unique em (tends_constant 1)
    (integral_limit em h (fun n => tentSeq_integral em C n) z))

end

end TratadoAnalisis.Chapter23
