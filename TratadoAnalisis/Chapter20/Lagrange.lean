import TratadoAnalisis.Chapter20.Rolle
import TratadoAnalisis.Chapter19.Algebra

/-! §20.3. Secante, valor medio y transporte a la función original. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

theorem diff_eq_zero (h : a - b = 0) : a = b := by
  have t := minus_plus a b
  rw [h, zero_plus] at t
  exact t.symm

variable {f g : RFun (closedSegment a b)}

def increment (h : a ≤ b) (f : RFun (closedSegment a b)) := f (hi h) - f (lo h)

def secantSlope (h : a < b) (f : RFun (closedSegment a b)) :=
  increment h.le f * recip (b - a) (ne_of_gt ((sub_pos_iff _ _).mpr h))

theorem secant_spec (h : a < b) (f : RFun (closedSegment a b)) :
    secantSlope h f * (b - a) = increment h.le f := div_cancel _ _

def secant (h : a < b) (f : RFun (closedSegment a b)) : RFun (closedSegment a b) :=
  addFun (constFun _ (f (lo h.le))) (scaleFun (secantSlope h f)
    (subFun (inclusion _) (constFun _ a)))

theorem secant_affine (h : a < b) (f : RFun (closedSegment a b)) (p : Point (closedSegment a b)) :
    secant h f p = secantSlope h f * p.val + (f (lo h.le) - secantSlope h f * a) := by
  change f (lo h.le) + secantSlope h f * (p.val - a) = _
  rw [times_minus, plus_comm]
  exact (plus_swap _ (-(secantSlope h f * a)) _).trans (plus_assoc _ _ _)

theorem secant_zeros (h : a < b) (f : RFun (closedSegment a b)) :
    subFun f (secant h f) (lo h.le) = 0 ∧ subFun f (secant h f) (hi h.le) = 0 := by
  constructor
  · change f (lo h.le) - (f (lo h.le) + secantSlope h f * (a - a)) = 0
    rw [sub_same, times_zero, plus_zero, sub_same]
  · change f (hi h.le) - (f (lo h.le) + secantSlope h f * (b - a)) = 0
    rw [secant_spec, increment, plus_comm, minus_plus, sub_same]

theorem secant_cont (h : a < b) (hf : Cont f) : Cont (subFun f (secant h f)) :=
  hf.sub ((continuous_const _ _).add (((continuous_inclusion _).sub
    (continuous_const _ _)).scale _))

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em

theorem secant_deriv (h : a < b) {p : Point (closedSegment a b)} (hd : Deriv f p d) :
    Deriv (subFun f (secant h f)) p (d - secantSlope h f) := by
  have t := ((deriv_inclusion p hd.acc).sub em (deriv_const p hd.acc a)).scale em (secantSlope h f)
  have k := (deriv_const p hd.acc (f (lo h.le))).add em t
  rw [minus_zero, times_one, zero_plus] at k
  exact hd.sub em k

include C

theorem lagrange (h : a < b) (hf : Cont f) (hd : InteriorDiff f) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧
      Deriv f p (secantSlope h f) ∧ increment h.le f = secantSlope h f * (b - a) := by
  have t : InteriorDiff (subFun f (secant h f)) := by
    intro p hp
    obtain ⟨d, k⟩ := hd p hp
    exact ⟨_, secant_deriv em h k⟩
  obtain ⟨l, r⟩ := secant_zeros h f
  obtain ⟨p, hp, k⟩ := rolle_zeros em C h (secant_cont h hf) t l r
  obtain ⟨d, v⟩ := hd p hp
  have e := diff_eq_zero ((secant_deriv em h v).unique em k)
  exact ⟨p, hp, e ▸ v, (secant_spec h f).symm⟩

theorem lagrange_sub {g : RFun D} {u v : Point D} (h : u.val < v.val)
    (sub : closedSegment u.val v.val ⊆ D)
    (hc : ∀ x : Point D, x.val ∈ closedSegment u.val v.val → ContAt g x)
    (hd : ∀ x : Point D, x.val ∈ Chapter15.segment u.val v.val → ∃ d, Deriv g x d) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧
      ∃ d, Deriv g p d ∧ g v - g u = d * (v.val - u.val) := by
  obtain ⟨p, hp, t, e⟩ := lagrange em C h (restrict_cont sub hc) (restrict_diff sub hd)
  exact ⟨⟨_, sub p.property⟩, hp, _, recover_deriv em sub hd hp t, e⟩

theorem mean_increment (hf : Cont f) (hd : InteriorDiff f) {u v : Point (closedSegment a b)}
    (h : u.val < v.val) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment u.val v.val ∧
      ∃ d, Deriv f p d ∧ f v - f u = d * (v.val - u.val) :=
  lagrange_sub em C h (sub_closed u v) (fun x _ => hf x) (fun x hx => hd x (sub_segment hx))

end

end TratadoAnalisis.Chapter20
