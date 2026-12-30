import TratadoAnalisis.Chapter19.Algebra

/-! §19.8. Lados activos, extremos y continuidad unilateral. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

def LeftDeriv (f : RFun D) (p : Point D) (L : El F) := LeftLimit (slope f p) p.val L
def RightDeriv (f : RFun D) (p : Point D) (L : El F) := RightLimit (slope f p) p.val L

variable {f : RFun D} {p : Point D}

theorem left_deriv_iff (ha : p.val ∈ derived (leftDomain (puncture p) p.val)) :
    LeftDeriv f p L ↔ ∀ ε : Rad F, ∃ δ : Rad F, ∀ z : Point (puncture p),
      0 < p.val-z.val → p.val-z.val < δ.val → mag (slope f p z - L) < ε.val :=
  left_iff ha

theorem right_deriv_iff (ha : p.val ∈ derived (rightDomain (puncture p) p.val)) :
    RightDeriv f p L ↔ ∀ ε : Rad F, ∃ δ : Rad F, ∀ z : Point (puncture p),
      0 < z.val-p.val → z.val-p.val < δ.val → mag (slope f p z - L) < ε.val :=
  right_iff ha

theorem side_acc_left (hp : a < p.val) (sub : Chapter15.segment a p.val ⊆ D) :
    p.val ∈ derived (leftDomain (puncture p) p.val) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨x,hx,h⟩ := (endpoints hp).2 r
  exact ⟨x,⟨⟨sub hx,ne_of_lt hx.2⟩,hx.2⟩,ne_of_lt hx.2,h⟩

theorem side_acc_right (hp : p.val < a) (sub : Chapter15.segment p.val a ⊆ D) :
    p.val ∈ derived (rightDomain (puncture p) p.val) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨x,hx,h⟩ := (endpoints hp).1 r
  exact ⟨x,⟨⟨sub hx,ne_of_gt hx.1⟩,hx.1⟩,ne_of_gt hx.1,h⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem LeftDeriv.unique (h : LeftDeriv f p L) (k : LeftDeriv f p M) :
    L = M := LeftLimit.unique em h k

theorem RightDeriv.unique (h : RightDeriv f p L) (k : RightDeriv f p M) :
    L = M := RightLimit.unique em h k

theorem active_derivatives (ha : p.val ∈ derived D) : Deriv f p L ↔
    (p.val ∈ derived (leftDomain (puncture p) p.val) → LeftDeriv f p L) ∧
    (p.val ∈ derived (rightDomain (puncture p) p.val) → RightDeriv f p L) :=
  active_sides em ((puncture_acc p).mp ha)

theorem derivative_endpoints (h : a < b) (g : RFun (closedSegment a b)) (L : El F) :
    (Deriv g ⟨a,le_rfl,h.le⟩ L ↔ RightDeriv g ⟨a,le_rfl,h.le⟩ L) ∧
    (Deriv g ⟨b,h.le,le_rfl⟩ L ↔ LeftDeriv g ⟨b,h.le,le_rfl⟩ L) ∧
    ∀ q : Point (closedSegment a b), q.val ∈ Chapter15.segment a b →
      (Deriv g q L ↔ LeftDeriv g q L ∧ RightDeriv g q L) := by
  refine ⟨right_only em ?_ (side_acc_right h segment_sub),
    left_only em (side_acc_left h segment_sub) ?_,fun q hq => ?_⟩
  · intro t
    obtain ⟨_,hx,_⟩ := acc_iff.mp t (unitRad F)
    exact (not_lt_of_ge hx.1.1.1) hx.2
  · intro t
    obtain ⟨_,hx,_⟩ := acc_iff.mp t (unitRad F)
    exact (not_lt_of_ge hx.1.1.2) hx.2
  · exact both_sides em (side_acc_left hq.1 (fun _ t =>
      ⟨t.1.le,le_trans t.2.le hq.2.le⟩)) (side_acc_right hq.2 (fun _ t =>
      ⟨le_trans hq.1.le t.1.le,t.2.le⟩))

theorem side_cont (sub : E ⊆ puncture p)
    (h : HasLimit (restrictFun (slope f p) sub) p.val L) :
    ContAt (restrictFun f (show {p.val} ∪ E ⊆ D from fun _ k =>
      k.elim (fun e => (Set.mem_singleton_iff.mp e).symm ▸ p.property)
        (fun t => (sub t).1))) ⟨p.val,Or.inl rfl⟩ := by
  apply Deriv.cont em (L := L)
  apply deriv_iff.mpr
  refine ⟨derived_mono (fun _ t => Or.inr t) h.1,fun ε => ?_⟩
  obtain ⟨δ,t⟩ := h.2 ε
  refine ⟨δ,fun z hz => ?_⟩
  have k : z.val ∈ E := z.property.1.resolve_left z.property.2
  exact t ⟨_, k⟩ z.property.2 hz

theorem mag_sides (F : OrderedFieldData.{u}) :
    let f : RFun (Set.univ : Set (El F)) := fun z => mag z.val
    let p : Point (Set.univ : Set (El F)) := ⟨0,trivial⟩
    LeftDeriv f p (-1) ∧ RightDeriv f p 1 ∧ ¬ DifferentiableAt f p := by
  intro f p
  have l := side_acc_left (p := p) (neg_one_lt_zero F) (Set.subset_univ _)
  have r := side_acc_right (p := p) (pos_one F) (Set.subset_univ _)
  have hl : LeftDeriv f p (-1) := by
    refine (limit_const _ l (-1)).congr ⟨unitRad F,fun z _ _ => ?_⟩
    apply Eq.symm
    apply (slope_eq f p ⟨_,z.property.1⟩).mpr
    change (z.val-0)*(-1) = mag z.val - mag 0
    have e := left_distance (show z.val < 0 from z.property.2)
    rw [minus_zero] at e
    have ne : mag z.val = -z.val := e.trans (zero_plus _)
    rw [mag_of_nonneg (le_refl (0 : El F)),minus_zero,minus_zero,ne,
      times_comm,neg_times,one_times]
  have hr : RightDeriv f p 1 := by
    refine (limit_const _ r 1).congr ⟨unitRad F,fun z _ _ => ?_⟩
    apply Eq.symm
    apply (slope_eq f p ⟨_,z.property.1⟩).mpr
    change (z.val-0)*1 = mag z.val - mag 0
    rw [mag_of_nonneg (show 0 < z.val from z.property.2).le,
      mag_of_nonneg (le_refl (0 : El F)),times_one]
  refine ⟨hl,hr,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨u,v⟩ := (both_sides em l r).mp hd
  exact (ne_of_lt (lt_trans (neg_one_lt_zero F) (pos_one F)))
    ((hl.unique em u).trans (hr.unique em v).symm)

omit em in
theorem mag_restricted (F : OrderedFieldData.{u}) :
    Deriv (D := closedSegment (0 : El F) 1) (fun z => mag z.val)
      ⟨0,le_rfl,(pos_one F).le⟩ 1 := by
  apply deriv_from_slope
  · exact derived_mono segment_sub ((endpoints (pos_one F)).1 |> fun h =>
      acc_iff.mpr fun r => by
        obtain ⟨x,hx,k⟩ := h r
        exact ⟨x,hx,ne_of_gt hx.1,k⟩)
  · intro z
    change (z.val-0)*1 = mag z.val - mag 0
    rw [mag_of_nonneg z.property.1.1,mag_of_nonneg (le_refl (0 : El F)),times_one]

end

end TratadoAnalisis.Chapter19
