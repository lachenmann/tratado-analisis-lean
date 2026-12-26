import TratadoAnalisis.Chapter17.Core

/-! §17.6.7. Contraejemplos a la uniformidad por parejas explícitas. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {x y a L M : El F}

def squareFun (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) :=
  fun x => x.val * x.val

def unitDomain (F : OrderedFieldData.{u}) := rightHalf (0 : El F) 1

def unitRecip (F : OrderedFieldData.{u}) : RFun (unitDomain F) :=
  fun x => recip x.val (ne_of_gt x.property.1)

theorem diff_squares (x y : El F) : x*x - y*y = (x-y)*(x+y) := by
  rw [times_plus, times_comm (x-y) x, times_minus, times_comm (x-y) y, times_minus,
    times_comm y x, sub_chain]

/-- La pareja 1/h + h, 1/h invalida el radio propuesto para la tolerancia 1. -/
theorem square_witness (r : Rad F) :
    ∃ x y : Point (Set.univ : Set (El F)), x.val ∈ ball y.val r ∧
      1 < mag (squareFun F x - squareFun F y) := by
  let h := half r.val
  have p : 0 < h := half_pos r.property
  let y := recip h (ne_of_gt p)
  have q : 0 < y := recip_pos p
  have e : y + h - y = h := by
    apply plus_cancel (z := y)
    rw [minus_plus, plus_comm y]
  refine ⟨⟨y+h, trivial⟩, ⟨y, trivial⟩, ?_, ?_⟩
  · change mag (y+h-y) < r.val
    rw [e, mag_of_nonneg p.le]
    exact half_lt r.property
  · change 1 < mag ((y+h)*(y+h)-y*y)
    rw [diff_squares, e, times_plus, show h*y = 1 from times_recip (ne_of_gt p), plus_comm]
    exact lt_of_lt_of_le (lt_plus _ (mul_pos_el p (lt_trans q (lt_plus _ p)))) (sides _).2

theorem square_not_uniform (F : OrderedFieldData.{u}) : ¬ Uniform (squareFun F) := by
  intro h
  obtain ⟨r, k⟩ := h (unitRad F)
  obtain ⟨x, y, l, t⟩ := square_witness r
  exact lt_asymm t (k x y l)

private theorem small_unit (r : Rad F) : ∃ h : El F, 0 < h ∧ h < r.val ∧ h < 1 := by
  rcases comparable r.val 1 with k | k
  · have l := half_lt r.property
    exact ⟨_, half_pos r.property, l, lt_of_lt_of_le l k⟩
  · have l := half_lt (pos_one F)
    exact ⟨_, half_pos (pos_one F), lt_of_lt_of_le l k, l⟩

/-- La pareja h/2, h se acerca al extremo excluido. El producto de los
denominadores permite comparar la distancia de los recíprocos con 1. -/
theorem unitRecip_witness (r : Rad F) :
    ∃ x y : Point (unitDomain F), x.val ∈ ball y.val r ∧
      1 < mag (unitRecip F x - unitRecip F y) := by
  obtain ⟨h, p, l, k⟩ := small_unit r
  have q := half_pos p
  have t := half_lt p
  have e : h - half h = half h := by
    apply plus_cancel (z := half h)
    rw [minus_plus, twice_half]
  have b : mag (half h - h) = half h := by
    rw [dist_symm, e, mag_of_nonneg q.le]
  refine ⟨⟨half h, q, (lt_trans t k).le⟩, ⟨h, p, k.le⟩, ?_, ?_⟩
  · change mag (half h - h) < r.val
    rw [b]
    exact lt_trans t l
  · change 1 < mag (recip (half h) (ne_of_gt q) - recip h (ne_of_gt p))
    apply (scale_lt _ _ (mul_pos_el (mag_strict (ne_of_gt q)) (mag_strict (ne_of_gt p)))).mp
    rw [one_times, reciprocal_error, b, mag_of_nonneg q.le, mag_of_nonneg p.le]
    have u := (scale_lt _ _ q).mpr k
    rwa [one_times, times_comm h] at u

theorem unitRecip_not_uniform (F : OrderedFieldData.{u}) : ¬ Uniform (unitRecip F) := by
  intro h
  obtain ⟨r, k⟩ := h (unitRad F)
  obtain ⟨x, y, l, t⟩ := unitRecip_witness r
  exact lt_asymm t (k x y l)

end

end TratadoAnalisis.Chapter17
