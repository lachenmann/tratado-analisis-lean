import TratadoAnalisis.Chapter20.Lipschitz

/-! §§20.1.6, 20.2.4 y 20.6.5. Derivadas en la frontera, hipótesis de Rolle y vértice de una función Lipschitz. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def cube (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) :=
  fun x => x.val*x.val*x.val

theorem endpoint_derivatives (F : OrderedFieldData.{u}) :
    let t := (pos_one F).le
    let i := inclusion (closedSegment (0 : El F) 1)
    (∀ x, i (lo t) ≤ i x ∧ i x ≤ i (hi t)) ∧
    Deriv i (lo t) 1 ∧ Deriv i (hi t) 1 ∧ (1 : El F) ≠ 0 :=
  ⟨fun x => x.property, deriv_inclusion _ (derived_mono (right_sub _ _) (right_acc (pos_one F))),
    deriv_inclusion _ (derived_mono (left_sub _ _) (left_acc (pos_one F))), ne_of_gt (pos_one F)⟩

theorem cube_not_extreme (F : OrderedFieldData.{u}) :
    ¬ LocalExtreme (cube F) ⟨0, trivial⟩ := by
  rintro (⟨r, k⟩ | ⟨r, k⟩)
  · have l : -half r.val ∈ ball 0 r := by
      change mag (-half r.val - 0) < r.val
      rw [minus_zero, mag_neg, mag_of_nonneg (half_pos r.property).le]
      exact half_lt r.property
    have t := k ⟨_, trivial⟩ l
    let h := half r.val
    have p : 0 < h := half_pos r.property
    have v := mul_pos_el (mul_pos_el p p) p
    change (0 : El F)*0*0 ≤ -h * -h * -h at t
    rw [zero_times, zero_times, neg_times h (-h), times_neg h h, neg_neg_el, times_neg] at t
    have u := (translate _ _ (h*h*h)).mpr t
    rw [zero_plus, opp_plus] at u
    exact not_le_of_gt v u
  · obtain ⟨x, hx, p⟩ := ball_right 0 r
    have t := k ⟨x, trivial⟩ hx
    change x*x*x ≤ 0*0*0 at t
    rw [zero_times, zero_times] at t
    exact not_le_of_gt (mul_pos_el (mul_pos_el p p) p) t

variable (em : ∀ t : Prop, t ∨ ¬t)
include em in
theorem cube_derivative (F : OrderedFieldData.{u}) :
    (∀ p, DifferentiableAt (cube F) p) ∧ Deriv (cube F) ⟨0, trivial⟩ 0 := by
  have h (p : Point (Set.univ : Set (El F))) := (deriv_square em p (whole_acc _)).mul em
    (deriv_inclusion p (whole_acc _))
  refine ⟨fun p => ⟨_, h p⟩, ?_⟩
  have z := h ⟨0, trivial⟩
  change Deriv (cube F) ⟨0, trivial⟩ ((0+0)*0 + 0*0*1) at z
  rwa [zero_plus, zero_times, zero_times, zero_plus] at z

def droppedEnd (F : OrderedFieldData.{u}) : RFun (closedSegment (0 : El F) 1) :=
  fun x => piece em (x.val < 1) x.val 0

def cusp (F : OrderedFieldData.{u}) : RFun (closedSegment (0 : El F) 1) :=
  fun x => mag (x.val - half 1)

theorem cusp_lipschitz (F : OrderedFieldData.{u}) : LipschitzWith (cusp F) 1 := by
  refine ⟨(pos_one F).le, fun x y => ?_⟩
  have t := reverse_triangle (x.val - half 1) (y.val - half 1)
  have e : x.val - half 1 - (y.val - half 1) = x.val - y.val := by
    change x.val - half 1 + -(y.val - half 1) = _
    rw [opp_diff, sub_chain]
  rw [e] at t
  rw [one_times]
  exact t

theorem cusp_endpoints (F : OrderedFieldData.{u}) :
    cusp F (lo (pos_one F).le) = cusp F (hi (pos_one F).le) := by
  have p := pos_one F
  change mag (0 - half (1 : El F)) = mag (1 - half 1)
  rw [left_distance (half_pos p), right_distance (half_lt p), minus_zero]
  apply plus_cancel (z := half 1)
  rw [twice_half, minus_plus]

def vertex (F : OrderedFieldData.{u}) : Point (closedSegment (0 : El F) 1) :=
  ⟨half 1, (half_pos (pos_one F)).le, (half_lt (pos_one F)).le⟩

theorem cusp_zero (F : OrderedFieldData.{u}) : cusp F (vertex F) = 0 := by
  change mag (half (1 : El F) - half 1) = 0
  rw [sub_same, mag_zero]

include em

theorem cusp_not_derivable (F : OrderedFieldData.{u}) :
    ¬ DifferentiableAt (cusp F) (vertex F) := by
  rintro ⟨d, hd⟩
  have he : GlobalExtreme (cusp F) (vertex F) := by
    left
    intro x
    rw [cusp_zero]
    exact mag_pos _
  have ed := fermat_segment em ⟨half_pos (pos_one F), half_lt (pos_one F)⟩ hd he
  have k : HasLimit (absFun (slope (cusp F) (vertex F))) (vertex F).val 1 := by
    apply (limit_const _ hd.1 1).congr
    refine ⟨unitRad F, fun z ne _ => ?_⟩
    change 1 = mag (slope (cusp F) (vertex F) z)
    apply times_cancel (ne_of_gt (dist_pos ne))
    rw [one_times, ← mag_mul, times_comm, slope_spec, cusp_zero, minus_zero,
      cusp, mag_of_nonneg (mag_pos _)]
    rfl
  have v := (HasLimit.absolute hd).unique em k
  rw [ed, mag_zero] at v
  exact ne_of_lt (pos_one F) v

theorem cusp_no_zero (F : OrderedFieldData.{u}) (p : Point (closedSegment (0 : El F) 1)) :
    ¬ Deriv (cusp F) p 0 := by
  intro h
  rcases em (p.val = half 1) with e | e
  · have eq : p = vertex F := Subtype.ext e
    exact cusp_not_derivable em F ⟨0, eq ▸ h⟩
  rcases comparable p.val (half 1) with k | k
  · have l := lt_of_le_of_ne k e
    obtain ⟨r, t⟩ := open_below _ _ l
    have a := (deriv_const p h.acc (half 1)).sub em (deriv_inclusion p h.acc)
    have v : Deriv (cusp F) p (0 - 1) := a.congr
      ⟨r, fun z _ b => (left_distance (show z.val < half 1 from t b)).symm⟩
      (left_distance l).symm
    have z := v.unique em h
    exact ne_of_lt (pos_one F) (diff_eq_zero z)
  · have l := lt_of_le_of_ne k (fun z => e z.symm)
    obtain ⟨r, t⟩ := open_above _ _ l
    have a := (deriv_inclusion p h.acc).sub em (deriv_const p h.acc (half 1))
    have v : Deriv (cusp F) p (1 - 0) := a.congr
      ⟨r, fun z _ b => (right_distance (show half 1 < z.val from t b)).symm⟩
      (right_distance l).symm
    exact ne_of_gt (pos_one F) (diff_eq_zero (v.unique em h))

theorem dropped_deriv (F : OrderedFieldData.{u}) (p : Point (closedSegment (0 : El F) 1))
    (hp : p.val ∈ Chapter15.segment 0 1) : Deriv (droppedEnd em F) p 1 := by
  obtain ⟨r, t⟩ := open_below 1 p.val hp.2
  refine (deriv_inclusion p (segment_acc hp)).congr ⟨r, fun z _ b => ?_⟩
    (piece_yes em hp.2 _ _).symm
  exact (piece_yes em (show z.val < 1 from t b) _ _).symm

theorem dropped_ends (F : OrderedFieldData.{u}) :
    droppedEnd em F (lo (pos_one F).le) = droppedEnd em F (hi (pos_one F).le) :=
  (piece_yes em (pos_one F) 0 0).trans (piece_no em (lt_irrefl (1 : El F)) 1 0).symm

theorem dropped_not_cont (F : OrderedFieldData.{u}) :
    ¬ ContAt (droppedEnd em F) (hi (pos_one F).le) := by
  intro h
  obtain ⟨r, t⟩ := h (halfRadius (unitRad F))
  obtain ⟨s, u⟩ := neighbor_inter (open_above _ _ (half_lt (pos_one F))) (ball_neighbor 1 r)
  obtain ⟨x, hx, l⟩ := ball_left 1 s
  have b : half 1 < x := (u hx).1
  let p : Point (closedSegment (0 : El F) 1) := ⟨x, (lt_trans (half_pos (pos_one F)) b).le, l.le⟩
  have e := t p (u hx).2
  change mag (piece em (x < 1) x 0 - piece em ((1 : El F) < 1) 1 0) < half 1 at e
  rw [piece_yes em l, piece_no em (lt_irrefl _), minus_zero, mag_of_nonneg p.property.1] at e
  exact lt_asymm b e

theorem identity_no_zero (F : OrderedFieldData.{u}) :
    let g := inclusion (closedSegment (0 : El F) 1)
    Cont g ∧ InteriorDiff g ∧ g (lo (pos_one F).le) ≠ g (hi (pos_one F).le) ∧
      ∀ x, ¬ Deriv g x 0 := by
  intro g
  refine ⟨continuous_inclusion _, fun x hx => ⟨1, deriv_inclusion x (segment_acc hx)⟩,
    ne_of_lt (pos_one F), fun x k => ?_⟩
  exact ne_of_lt (pos_one F) (k.unique em (deriv_inclusion x k.acc))

theorem dropped_no_zero (F : OrderedFieldData.{u}) :
    InteriorDiff (droppedEnd em F) ∧
      ∀ x : Point (closedSegment (0 : El F) 1), x.val ∈ Chapter15.segment 0 1 →
      ¬ Deriv (droppedEnd em F) x 0 :=
  ⟨fun x hx => ⟨_, dropped_deriv em F x hx⟩,
    fun x hx k => ne_of_lt (pos_one F) (k.unique em (dropped_deriv em F x hx))⟩

end

end TratadoAnalisis.Chapter20
