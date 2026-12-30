import TratadoAnalisis.Chapter21.Monotone

/-! §§21.4.6 y 21.8.4–5. Característica de la copia racional y escalón con un salto. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

variable (em : ∀ p : Prop, p ∨ ¬p)

def dirichlet (a b : El F) : RFun (closedSegment a b) :=
  fun x => piece em (x.val ∈ rationalLine F) 1 0

def stepFun (a b c : El F) : RFun (closedSegment a b) :=
  fun x => piece em (x.val < c) 0 1

theorem dirichlet_bounds : Controls (dirichlet em a b) a b 0 1 := by
  intro x _
  unfold dirichlet
  rcases em (x.val ∈ rationalLine F) with h | h
  · rw [piece_yes em h]
    exact ⟨(pos_one F).le,le_rfl⟩
  · rw [piece_no em h]
    exact ⟨le_rfl,(pos_one F).le⟩

theorem dirichlet_gap (C : Complete F) (p : Bracket (dirichlet em a b) x y l u)
    (s : closedSegment x y ⊆ closedSegment a b) : l ≤ 0 ∧ y-x ≤ u := by
  induction p with
  | @cell x y m M h p =>
    rcases em (x = y) with e | e
    · subst y
      rw [sub_same,times_zero,times_zero]
      exact ⟨le_rfl,le_rfl⟩
    have t := lt_of_le_of_ne h e
    obtain ⟨z,hz,iz⟩ := dense_intervals.mp (dense_irrationals em C) x y t
    obtain ⟨w,hw,iw⟩ := dense_intervals.mp (dense_rationals em C) x y t
    have hm := (p ⟨z,s (segment_sub hz)⟩ (segment_sub hz)).1
    have hM := (p ⟨w,s (segment_sub hw)⟩ (segment_sub hw)).2
    change m ≤ piece em (z ∈ rationalLine F) 1 0 at hm
    change piece em (w ∈ rationalLine F) 1 0 ≤ M at hM
    rw [piece_no em (show z ∉ rationalLine F from iz)] at hm
    rw [piece_yes em iw] at hM
    have l := (sub_nonneg_iff _ _).mpr h
    have k := mul_le_el hm l
    have v := mul_le_el hM l
    rw [zero_times] at k
    rw [one_times] at v
    exact ⟨k,v⟩
  | join h k ih ik =>
    obtain ⟨hl,hu⟩ := ih (Set.Subset.trans (seg_sub le_rfl k.order) s)
    obtain ⟨sl,su⟩ := ik (Set.Subset.trans (seg_sub h.order le_rfl) s)
    have t := add_le_add_el hl sl
    have v := add_le_add_el hu su
    rw [zero_plus] at t
    rw [plus_comm (_ - _) (_ - _),sub_chain] at v
    exact ⟨t,v⟩

theorem dirichlet_not_integrable (C : Complete F) (hab : a < b) :
    ¬ Integrable (dirichlet em a b) a b := by
  rintro ⟨_,h⟩
  obtain ⟨l,u,p,k⟩ := h.gap ⟨b-a,(sub_pos_iff _ _).mpr hab⟩
  obtain ⟨hl,hu⟩ := dirichlet_gap em C p (Set.Subset.refl _)
  have t := diff_mono hu hl
  rw [minus_zero] at t
  exact not_lt_of_ge t k

theorem step_left {x : Point (closedSegment a b)} (h : x.val < c) :
    stepFun em a b c x = 0 := piece_yes em h _ _

theorem step_right {x : Point (closedSegment a b)} (h : c ≤ x.val) :
    stepFun em a b c x = 1 := piece_no em (not_lt_of_ge h) _ _

theorem step_bounds (x : Point (closedSegment a b)) :
    0 ≤ stepFun em a b c x ∧ stepFun em a b c x ≤ 1 := by
  rcases split_lt em x.val c with h | h
  · rw [step_left em h]
    exact ⟨le_rfl,(pos_one F).le⟩
  · rw [step_right em h]
    exact ⟨(pos_one F).le,le_rfl⟩

theorem step_increasing (a b c : El F) : Increasing (stepFun em a b c) := by
  intro x y h
  rcases split_lt em x.val c with k | k
  · rw [step_left em k]
    exact (step_bounds em _).1
  · rw [step_right em k,step_right em (le_trans k h)]

theorem step_discontinuous (ac : a < c) (cb : c ≤ b) :
    ¬ ContAt (stepFun em a b c) ⟨c,ac.le,cb⟩ := by
  intro h
  obtain ⟨δ,t⟩ := h (unitRad F)
  obtain ⟨x,hx,k⟩ := (endpoints ac).2 δ
  let p : Point (closedSegment a b) := ⟨x,hx.1.le,le_trans hx.2.le cb⟩
  have e := t p k
  change mag (stepFun em a b c p - stepFun em a b c ⟨c,ac.le,cb⟩) < 1 at e
  rw [step_left em (x := p) hx.2,step_right em (x := ⟨c,ac.le,cb⟩) le_rfl,
    dist_symm,minus_zero,mag_one] at e
  exact lt_irrefl _ e

theorem step_integral_left (ac : a < c) (cb : c ≤ b) :
    HasIntegral (stepFun em a b c) a c 0 := by
  refine ⟨ac.le,seg_sub le_rfl cb,⟨0,1,fun x _ => step_bounds em x⟩,fun ε => ?_⟩
  obtain ⟨x,hx,k⟩ := (endpoints ac).2 ε
  have p : Controls (stepFun em a b c) a x 0 0 := by
    intro y hy
    rw [step_left em (x := y) (lt_of_le_of_lt hy.2 hx.2)]
    exact ⟨le_rfl,le_rfl⟩
  have q : Controls (stepFun em a b c) x c 0 1 := fun y _ => step_bounds em y
  have w := (Bracket.cell hx.1.le p).join (Bracket.cell hx.2.le q)
  rw [zero_times,zero_times,one_times,zero_plus,zero_plus] at w
  refine ⟨_,_,w,le_rfl,(sub_nonneg_iff _ _).mpr hx.2.le,?_⟩
  rw [minus_zero]
  exact lt_of_le_of_lt (sides _).2 (by rw [dist_symm]; exact k)

theorem step_integral (ac : a < c) (cb : c ≤ b) :
    HasIntegral (stepFun em a b c) a b (b-c) := by
  have t := exact_constant (f := stepFun em a b c) (r := 1)
    cb (seg_sub ac.le le_rfl) fun p hp => step_right em hp.1
  have h := (step_integral_left em ac cb).join t
  rwa [zero_plus,one_times] at h

end

end TratadoAnalisis.Chapter21
