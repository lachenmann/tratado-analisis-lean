import TratadoAnalisis.Chapter12.RationalUniqueness
import TratadoAnalisis.Abstract.ReverseTriangle
import TratadoAnalisis.Abstract.Chapter04Intervals

/-! Cálculo de errores en el cuerpo ordenado del capítulo 4. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.AbsoluteValue
open AbstractCompleteness.Chapter04Intervals

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {x y z w : El F}

theorem zero_plus (x : El F) : 0 + x = x := (plus_comm _ _).trans (plus_zero x)
theorem sub_same (x : El F) : x - x = 0 := plus_neg x
theorem opp_plus (x : El F) : -x + x = 0 := (plus_comm _ _).trans (plus_neg x)

theorem sub_chain (x y z : El F) : x - y + (y - z) = x - z := by
  change x - y + (y + -z) = x - z
  rw [← plus_assoc, minus_plus]
  rfl

theorem opp_diff (x y : El F) : -(x - y) = y - x :=
  (neg_eq ((sub_chain y x y).trans (sub_same y))).symm

theorem add_le_add_el (h : x ≤ y) (k : z ≤ w) : x + z ≤ y + w := by
  apply le_trans ((translate _ _ z).mpr h)
  rw [plus_comm y, plus_comm y]
  exact (translate _ _ y).mpr k

theorem add_lt_add_el (h : x < y) (k : z < w) : x + z < y + w := by
  apply lt_trans ((translate_lt _ _ z).mpr h)
  rw [plus_comm y, plus_comm y]
  exact (translate_lt _ _ y).mpr k

theorem lt_plus (x : El F) (h : 0 < y) : x < x + y := by
  have l := (translate_lt _ _ x).mpr h
  rw [zero_plus, plus_comm y] at l
  exact l

theorem sub_lt_iff (x y z : El F) : x - y < z ↔ x < z + y := by
  rw [← translate_lt (x - y) z y, minus_plus]

theorem sub_le_iff (x y z : El F) : x - y ≤ z ↔ x ≤ z + y := by
  rw [← translate (x - y) z y, minus_plus]

theorem sub_pos_iff (x y : El F) : 0 < x - y ↔ y < x := by
  rw [← translate_lt 0 (x - y) y, zero_plus, minus_plus]

theorem sub_nonneg_iff (x y : El F) : 0 ≤ x - y ↔ y ≤ x := by
  rw [← translate 0 (x - y) y, zero_plus, minus_plus]

theorem sub_small (x : El F) (h : 0 < y) : x - y < x :=
  (sub_lt_iff _ _ _).mpr (lt_plus x h)

theorem diff_witness (x y : El F) : F.plus (x - y).val y.val x.val := by
  have h := plus_spec (x - y) y
  rw [minus_plus] at h
  exact h

theorem opp_spec (x : El F) : IsAdditiveOpposite F.S F.z F.plus x.val (-x).val := by
  have a := plus_spec x (-x)
  have b := plus_spec (-x) x
  rw [plus_neg] at a
  rw [opp_plus] at b
  exact ⟨x.mem, (-x).mem, a, b⟩

theorem mag_unique (x : El F) :
    ∃! a, a ∈ F.S ∧ IsAbsoluteValue F.S F.z F.plus F.ord x.val a := by
  obtain ⟨a, ha, hu⟩ := TA_DEF_00071_absolute_exists_unique F.laws x.mem
  exact ⟨a, ⟨(absolute_mem ha).2, ha⟩, fun _ h => hu _ h.2⟩

def mag (x : El F) : El F := out F _ (mag_unique x)

theorem mag_spec (x : El F) : IsAbsoluteValue F.S F.z F.plus F.ord x.val (mag x).val :=
  (output_spec (mag_unique x)).2

theorem mag_pos (x : El F) : 0 ≤ mag x := absolute_nonnegative F.laws (mag_spec x)
theorem mag_of_nonneg (h : 0 ≤ x) : mag x = x :=
  El.ext (absolute_of_nonnegative F.laws (mag_spec x) h)

theorem mag_neg (x : El F) : mag (-x) = mag x :=
  El.ext (absolute_opposite F.laws (opp_spec x) (mag_spec x) (mag_spec _))

theorem mag_le (x y : El F) : mag x ≤ y ↔ -y ≤ x ∧ x ≤ y :=
  absolute_le_iff F.laws (mag_spec x) (opp_spec y)

theorem sides (x : El F) : -mag x ≤ x ∧ x ≤ mag x := (mag_le x _).mp le_rfl

theorem mag_lt (x y : El F) : mag x < y ↔ x < y ∧ -x < y := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_lt (sides x).2 h, lt_of_le_of_lt (sides (-x)).2 ?_⟩
    rwa [mag_neg]
  · intro h
    rcases comparable 0 x with a | a
    · rw [mag_of_nonneg a]
      exact h.1
    · have e : mag x = -x := El.ext (absolute_of_nonpositive F.laws (opp_spec x) (mag_spec x) a)
      exact e.symm ▸ h.2

theorem error_lt (x y ε : El F) : mag (x - y) < ε ↔ y - ε < x ∧ x < y + ε := by
  rw [mag_lt, opp_diff, sub_lt_iff, sub_lt_iff, sub_lt_iff, plus_comm ε, plus_comm ε]
  exact and_comm

theorem mag_add (x y : El F) : mag (x + y) ≤ mag x + mag y :=
  TA_THM_00035_triangle F.laws (mag_spec x) (mag_spec y) (mag_spec _)
    (mag x + mag y).mem (plus_spec x y) (plus_spec _ _)

theorem mag_mul (x y : El F) : mag (x * y) = mag x * mag y :=
  El.ext (absolute_mul F.laws (mag_spec x) (mag_spec y) (mag_spec _)
    (mag x * mag y).mem (times_spec x y) (times_spec _ _))

theorem reverse_triangle (x y : El F) : mag (mag x - mag y) ≤ mag (x - y) :=
  TA_COR_00010_reverse_triangle F.laws (mag_spec x) (mag_spec y)
    (mag_spec _) (mag_spec _) (diff_witness x y) (diff_witness _ _)

theorem mul_pos_el (a : 0 < x) (b : 0 < y) : 0 < x * y := by
  have h := (scale_lt _ _ b).mpr a
  rwa [times_comm 0, times_zero] at h

theorem mul_le_el (a : x ≤ y) (b : 0 ≤ z) : x * z ≤ y * z :=
  AbstractCompleteness.Density0009.rel_mul_right_mono_nonnegative_manual _ _ _ _ _ _ F.laws
    _ _ _ _ _ x.mem y.mem z.mem (x*z).mem (y*z).mem a b (times_spec x z) (times_spec y z)

theorem recip_pos (h : 0 < x) : 0 < recip x (ne_of_gt h) := by
  apply (scale_lt _ _ h).mp
  rw [times_comm 0, times_zero, times_comm, times_recip]
  exact pos_one F

theorem two_pos (F : OrderedFieldData.{u}) : (0 : El F) < 1 + 1 :=
  lt_trans (pos_one F) (lt_plus _ (pos_one F))

def halfUnit (F : OrderedFieldData.{u}) := recip (1 + 1 : El F) (ne_of_gt (two_pos F))
def half (x : El F) := x * halfUnit F

theorem halfUnit_pos (F : OrderedFieldData.{u}) : 0 < halfUnit F := recip_pos (two_pos F)
theorem half_pos (h : 0 < x) : 0 < half x := mul_pos_el h (halfUnit_pos F)
theorem twice_half (x : El F) : half x + half x = x := by
  have h := div_cancel x (ne_of_gt (two_pos F))
  rw [times_plus, times_one] at h
  exact h

theorem unit_split (F : OrderedFieldData.{u}) : halfUnit F + halfUnit F = 1 := by
  have h := twice_half (1 : El F)
  unfold half at h
  rwa [times_comm, times_one] at h

theorem half_lt (h : 0 < x) : half x < x := by
  have k := lt_plus (half x) (half_pos h)
  rwa [twice_half] at k

theorem error_add (a : mag x < half z) (b : mag y < half z) : mag (x + y) < z := by
  have h := add_lt_add_el a b
  rw [twice_half] at h
  exact lt_of_le_of_lt (mag_add _ _) h

end

end TratadoAnalisis.Chapter13
