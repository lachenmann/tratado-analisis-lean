import TratadoAnalisis.Chapter20.Monotone

/-! §20.7. Darboux se obtiene por extremos de una diferencia afín, sin continuidad de la derivada. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {f : RFun D} {u v : Point D}
include em C

theorem opposite_deriv_zero (h : u.val < v.val) (sub : closedSegment u.val v.val ⊆ D)
    (hd : ∀ p : Point D, p.val ∈ closedSegment u.val v.val → DifferentiableAt f p)
    (du : Deriv f u L) (dv : Deriv f v M) (k : StrictBetween L M 0) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧ Deriv f p 0 := by
  let g := restrictFun f sub
  have hc : Cont g := by
    apply restrict_cont
    intro p hp
    obtain ⟨_, t⟩ := hd p hp
    exact t.cont em
  have dl : Deriv g (lo h.le) L :=
    du.restrict sub ⟨le_rfl, h.le⟩ (derived_mono (right_sub _ _) (right_acc h))
  have dr : Deriv g (hi h.le) M :=
    dv.restrict sub ⟨h.le, le_rfl⟩ (derived_mono (left_sub _ _) (left_acc h))
  have ru := right_slope_limit dl (right_acc h)
  have lv := left_slope_limit dr (left_acc h)
  have interior_of_extreme (p : Point (closedSegment u.val v.val))
      (l : p ≠ lo h.le) (r : p ≠ hi h.le) : p.val ∈ Chapter15.segment u.val v.val :=
    ⟨lt_of_le_of_ne p.property.1 (fun t => l (Subtype.ext t.symm)),
      lt_of_le_of_ne p.property.2 (fun t => r (Subtype.ext t))⟩
  have he : ∃ p : Point (closedSegment u.val v.val),
      p.val ∈ Chapter15.segment u.val v.val ∧ GlobalExtreme g p := by
    obtain ⟨p, q, b⟩ := weierstrass_segment em C h.le hc
    rcases k with k | k
    · have l : LocalMin g p := ⟨unitRad F, fun x _ => (b x).1⟩
      refine ⟨p, interior_of_extreme p ?_ ?_, Or.inl fun x => (b x).1⟩
      · exact fun e => not_le_of_gt k.1 (min_right em (e ▸ l) ru)
      · exact fun e => not_le_of_gt k.2 (min_left em (e ▸ l) lv)
    · have l : LocalMax g q := ⟨unitRad F, fun x _ => (b x).2⟩
      refine ⟨q, interior_of_extreme q ?_ ?_, Or.inr fun x => (b x).2⟩
      · exact fun e => not_le_of_gt k.2 (max_right em (e ▸ l) ru)
      · exact fun e => not_le_of_gt k.1 (max_left em (e ▸ l) lv)
  obtain ⟨p, hp, he⟩ := he
  obtain ⟨d, t⟩ := hd ⟨_, sub p.property⟩ p.property
  have e := fermat_segment em hp (t.restrict sub p.property (segment_acc hp)) he
  exact ⟨⟨_, sub p.property⟩, hp, e ▸ t⟩

theorem oriented_zero (h : u.val < v.val) (sub : closedSegment u.val v.val ⊆ D)
    (hd : ∀ p : Point D, p.val ∈ closedSegment u.val v.val → DifferentiableAt f p)
    (du : Deriv f u L) (dv : Deriv f v M) (l : L < 0) (r : 0 < M) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧ Deriv f p 0 :=
  opposite_deriv_zero em C h sub hd du dv (Or.inl ⟨l, r⟩)

omit C in
theorem deriv_tilt {p : Point D} (k : Deriv f p L) (c : El F) :
    Deriv (subFun f (scaleFun c (inclusion D))) p (L-c) := by
  have h := k.sub em ((deriv_inclusion p k.acc).scale em c)
  rwa [times_one] at h

theorem darboux_segment (h : u.val < v.val) (sub : closedSegment u.val v.val ⊆ D)
    (hd : ∀ p : Point D, p.val ∈ closedSegment u.val v.val → DifferentiableAt f p)
    (du : Deriv f u L) (dv : Deriv f v M) (k : StrictBetween L M c) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧ Deriv f p c := by
  have t : StrictBetween (L-c) (M-c) 0 := by
    unfold StrictBetween
    rw [sub_lt_iff, sub_pos_iff, sub_lt_iff, sub_pos_iff, zero_plus]
    exact k
  have hg : ∀ p : Point D, p.val ∈ closedSegment u.val v.val →
      DifferentiableAt (subFun f (scaleFun c (inclusion D))) p := by
    intro p hp
    obtain ⟨_, z⟩ := hd p hp
    exact ⟨_, deriv_tilt em z c⟩
  obtain ⟨p, hp, z⟩ := opposite_deriv_zero em C h sub hg
    (deriv_tilt em du c) (deriv_tilt em dv c) t
  obtain ⟨d, l⟩ := hd p (segment_sub hp)
  have e := diff_eq_zero ((deriv_tilt em l c).unique em z)
  exact ⟨p, hp, e ▸ l⟩

theorem darboux (i : Interval D) (hd : ∀ p : Point D, p.val ∈ interior D → DifferentiableAt f p)
    (hu : u.val ∈ interior D) (hv : v.val ∈ interior D) (h : u.val < v.val)
    (du : Deriv f u L) (dv : Deriv f v M) (k : StrictBetween L M c) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧ Deriv f p c := by
  have sub := i _ u.property _ v.property h.le
  refine darboux_segment em C h sub (fun p hp => hd p ?_) du dv k
  rcases segment_cases em hp with l | l | l
  · exact l.symm ▸ hu
  · exact l.symm ▸ hv
  · exact interior_mono sub (segment_interior l)

theorem nonvanishing_sign {g : RFun (closedSegment a b)}
    (hf : Cont g) (hd : InteriorDiff g) (nz : AllDeriv g (fun t => t ≠ 0)) :
    (AllDeriv g (fun t => 0 < t) ∧ Increasing g) ∨
    (AllDeriv g (fun t => t < 0) ∧ Decreasing g) := by
  have bad (p q : Point (closedSegment a b)) (hp : p.val ∈ Chapter15.segment a b)
      (hq : q.val ∈ Chapter15.segment a b) (l : p.val < q.val) (x y : El F)
      (dx : Deriv g p x) (dy : Deriv g q y) (k : StrictBetween x y 0) : False := by
    obtain ⟨r, hr, t⟩ := darboux_segment em C l (sub_closed p q)
      (fun s hs => hd s ⟨lt_of_lt_of_le hp.1 hs.1, lt_of_le_of_lt hs.2 hq.2⟩) dx dy k
    exact nz r (sub_segment hr) _ t rfl
  rcases em (∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧
      ∃ x, Deriv g p x ∧ x < 0) with t | t
  · obtain ⟨p, hp, x, dx, hx⟩ := t
    have neg : AllDeriv g (fun t => t < 0) := by
      intro q hq y dy
      refine lt_of_le_of_ne (le_of_no_lt em fun hy => ?_) (nz q hq y dy)
      have ne : p.val ≠ q.val := by
        intro e
        have z := dx.unique em (show Deriv g p y from (Subtype.ext e : p = q).symm ▸ dy)
        exact ne_of_lt (lt_trans hx hy) z
      rcases comparable p.val q.val with l | l
      · exact bad p q hp hq (lt_of_le_of_ne l ne) x y dx dy (Or.inl ⟨hx, hy⟩)
      · exact bad q p hq hp (lt_of_le_of_ne l ne.symm) y x dy dx (Or.inr ⟨hx, hy⟩)
    exact Or.inr ⟨neg, (monotonicity em C hf hd).2.2.2 neg⟩
  · have pos : AllDeriv g (fun t => 0 < t) := by
      intro p hp d hd
      exact lt_of_le_of_ne (le_of_no_lt em fun h => t ⟨p, hp, d, hd, h⟩) (nz p hp d hd).symm
    exact Or.inl ⟨pos, (monotonicity em C hf hd).2.2.1 pos⟩

end

end TratadoAnalisis.Chapter20
