import TratadoAnalisis.Chapter19.Core
import TratadoAnalisis.Chapter18.Compactness

/-! §20.1. Extremos relativos y signos de las dos pendientes laterales. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {f : RFun D} {p : Point D}

def LocalMin (f : RFun D) (p : Point D) :=
  ∃ r : Rad F, ∀ x : Point D, x.val ∈ ball p.val r → f p ≤ f x

def LocalMax (f : RFun D) (p : Point D) :=
  ∃ r : Rad F, ∀ x : Point D, x.val ∈ ball p.val r → f x ≤ f p

def LocalExtreme (f : RFun D) (p : Point D) := LocalMin f p ∨ LocalMax f p

def StrictLocalMin (f : RFun D) (p : Point D) := Near D p.val (fun x => f p < f x)
def StrictLocalMax (f : RFun D) (p : Point D) := Near D p.val (fun x => f x < f p)
def GlobalExtreme (f : RFun D) (p : Point D) := (∀ x, f p ≤ f x) ∨ (∀ x, f x ≤ f p)

theorem GlobalExtreme.localExtreme (h : GlobalExtreme f p) : LocalExtreme f p :=
  h.imp (fun k => ⟨unitRad F, fun x _ => k x⟩) (fun k => ⟨unitRad F, fun x _ => k x⟩)

theorem interior_sides (h : a ∈ interior D) :
    a ∈ derived (leftDomain D a) ∧ a ∈ derived (rightDomain D a) := by
  constructor
  · apply acc_iff.mpr
    intro r
    obtain ⟨s, k⟩ := neighbor_inter (show Neighbor D a from h) (ball_neighbor a r)
    obtain ⟨x, hx, l⟩ := ball_left a s
    exact ⟨x, ⟨(k hx).1, l⟩, ne_of_lt l, (k hx).2⟩
  · apply acc_iff.mpr
    intro r
    obtain ⟨s, k⟩ := neighbor_inter (show Neighbor D a from h) (ball_neighbor a r)
    obtain ⟨x, hx, l⟩ := ball_right a s
    exact ⟨x, ⟨(k hx).1, l⟩, ne_of_gt l, (k hx).2⟩

theorem segment_interior (h : c ∈ Chapter15.segment a b) :
    c ∈ interior (closedSegment a b) := by
  rw [interior_closed_segment]
  exact h

theorem segment_acc (h : c ∈ Chapter15.segment a b) : c ∈ derived (closedSegment a b) :=
  derived_mono segment_sub (open_acc (open_segment _ _) h)

theorem left_acc (h : a < b) : b ∈ derived (leftDomain (closedSegment a b) b) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨s, k⟩ := neighbor_inter (open_above a b h) (ball_neighbor b r)
  obtain ⟨x, hx, l⟩ := ball_left b s
  have t : a < x := (k hx).1
  exact ⟨x, ⟨⟨t.le, l.le⟩, l⟩, ne_of_lt l, (k hx).2⟩

theorem right_acc (h : a < b) : a ∈ derived (rightDomain (closedSegment a b) a) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨s, k⟩ := neighbor_inter (open_below b a h) (ball_neighbor a r)
  obtain ⟨x, hx, l⟩ := ball_right a s
  have t : x < b := (k hx).1
  exact ⟨x, ⟨⟨l.le, t.le⟩, l⟩, ne_of_gt l, (k hx).2⟩

theorem left_slope_limit (h : Deriv f p d) (k : p.val ∈ derived (leftDomain D p.val)) :
    LeftLimit (slope f p) p.val d := by
  have sub : leftDomain D p.val ⊆ leftDomain (puncture p) p.val :=
    fun x hx => ⟨⟨hx.1, ne_of_lt (show x < p.val from hx.2)⟩, hx.2⟩
  exact HasLimit.restrict h (left_sub _ _) (derived_mono sub k)

theorem right_slope_limit (h : Deriv f p d) (k : p.val ∈ derived (rightDomain D p.val)) :
    RightLimit (slope f p) p.val d := by
  have sub : rightDomain D p.val ⊆ rightDomain (puncture p) p.val :=
    fun x hx => ⟨⟨hx.1, ne_of_gt (show p.val < x from hx.2)⟩, hx.2⟩
  exact HasLimit.restrict h (right_sub _ _) (derived_mono sub k)

theorem slope_right_sign (f : RFun D) (p : Point D) (x : Point (puncture p))
    (l : p.val < x.val) :
    (0 ≤ slope f p x ↔ f p ≤ f ⟨_, x.property.1⟩) ∧
    (slope f p x ≤ 0 ↔ f ⟨_, x.property.1⟩ ≤ f p) := by
  have t := (sub_pos_iff _ _).mpr l
  rw [← Chapter12.scale 0 _ t, ← Chapter12.scale (slope f p x) 0 t, zero_times,
    times_comm (slope f p x), slope_spec, sub_nonneg_iff, sub_le_iff, zero_plus]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem slope_left_sign (f : RFun D) (p : Point D) (x : Point (puncture p))
    (l : x.val < p.val) :
    (0 ≤ slope f p x ↔ f ⟨_, x.property.1⟩ ≤ f p) ∧
    (slope f p x ≤ 0 ↔ f p ≤ f ⟨_, x.property.1⟩) := by
  have t := (sub_pos_iff _ _).mpr l
  have e : slope f p x * (p.val - x.val) = f p - f ⟨_, x.property.1⟩ := by
    rw [← opp_diff, times_comm, neg_times, slope_spec, opp_diff]
  rw [← Chapter12.scale 0 _ t, ← Chapter12.scale (slope f p x) 0 t, zero_times,
    e, sub_nonneg_iff, sub_le_iff, zero_plus]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem min_left (h : LocalMin f p) (k : LeftLimit (slope f p) p.val d) : d ≤ 0 := by
  obtain ⟨r, t⟩ := h
  exact HasLimit.order em k (limit_const _ k.1 0)
    ⟨r, fun x _ b => (slope_left_sign f p ⟨_, x.property.1⟩ x.property.2).2.mpr
      (t ⟨_, x.property.1.1⟩ b)⟩

theorem min_right (h : LocalMin f p) (k : RightLimit (slope f p) p.val d) : 0 ≤ d := by
  obtain ⟨r, t⟩ := h
  exact HasLimit.order em (limit_const _ k.1 0) k
    ⟨r, fun x _ b => (slope_right_sign f p ⟨_, x.property.1⟩ x.property.2).1.mpr
      (t ⟨_, x.property.1.1⟩ b)⟩

theorem max_left (h : LocalMax f p) (k : LeftLimit (slope f p) p.val d) : 0 ≤ d := by
  obtain ⟨r, t⟩ := h
  exact HasLimit.order em (limit_const _ k.1 0) k
    ⟨r, fun x _ b => (slope_left_sign f p ⟨_, x.property.1⟩ x.property.2).1.mpr
      (t ⟨_, x.property.1.1⟩ b)⟩

theorem max_right (h : LocalMax f p) (k : RightLimit (slope f p) p.val d) : d ≤ 0 := by
  obtain ⟨r, t⟩ := h
  exact HasLimit.order em k (limit_const _ k.1 0)
    ⟨r, fun x _ b => (slope_right_sign f p ⟨_, x.property.1⟩ x.property.2).2.mpr
      (t ⟨_, x.property.1.1⟩ b)⟩

theorem fermat (hi : p.val ∈ interior D) (hd : Deriv f p d) (he : LocalExtreme f p) :
    d = 0 := by
  obtain ⟨l, r⟩ := interior_sides hi
  have u := left_slope_limit hd l
  have v := right_slope_limit hd r
  rcases he with h | h
  · exact le_antisymm (min_left em h u) (min_right em h v)
  · exact le_antisymm (max_right em h v) (max_left em h u)

theorem fermat_segment {g : RFun (closedSegment a b)} {q : Point (closedSegment a b)}
    (hi : q.val ∈ Chapter15.segment a b) (hd : Deriv g q d) (he : GlobalExtreme g q) :
    d = 0 := fermat em (segment_interior hi) hd he.localExtreme

end

end TratadoAnalisis.Chapter20
