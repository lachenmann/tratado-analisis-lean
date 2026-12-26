import TratadoAnalisis.Chapter16.Inversion

/-! §16.6.9. Límites del recíproco en cero y en cada extremo de la recta. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {x y a L M : El F}

def ray (F : OrderedFieldData.{u}) (d : Direction) : Set (El F) := {x | Beyond d 0 x}

def rayRecip (F : OrderedFieldData.{u}) (d : Direction) : RFun (ray F d) :=
  fun x => recip x.val (ray_ne_zero x.property)

variable {d : Direction}

theorem ray_positive (x : Point (ray F d)) : 0 < orient d x.val :=
  beyond_zero.mp x.property

theorem orient_mem_ray (d : Direction) (h : 0 < x) : orient d x ∈ ray F d := by
  apply beyond_zero.mpr
  rw [orient_twice]
  exact h

theorem ray_unbounded (F : OrderedFieldData.{u}) (d : Direction) : Unbounded (ray F d) d := by
  intro R
  refine ⟨⟨_, orient_mem_ray d (upper_pos R)⟩, ?_⟩
  change Beyond d R (orient d (mag R + 1))
  rw [beyond_iff, orient_twice]
  exact orient_upper d R

theorem ray_acc (F : OrderedFieldData.{u}) (d : Direction) : (0 : El F) ∈ derived (ray F d) := by
  apply acc_iff.mpr
  intro r
  have p := half_pos r.property
  have m := orient_mem_ray d p
  refine ⟨_, m, ray_ne_zero (d := d) m, ?_⟩
  change mag (orient d (half r.val) - 0) < r.val
  rw [minus_zero, orient_mag, mag_of_nonneg p.le]
  exact half_lt r.property

theorem ray_recip_orient (x : Point (ray F d)) :
    rayRecip F d x = orient d (recip (orient d x.val) (ne_of_gt (ray_positive x))) := by
  apply times_cancel (ray_ne_zero (d := d) x.property)
  rw [rayRecip, inv_times, times_comm _ x.val, orient_mul, times_comm x.val,
    ← orient_mul, inv_times]

theorem reciprocal_at_zero (F : OrderedFieldData.{u}) (d : Direction) :
    InfiniteAt (rayRecip F d) 0 d := by
  refine ⟨ray_acc F d, fun M => ⟨inverseRadius M, fun x _ t => ?_⟩⟩
  have p := ray_positive x
  change mag (x.val - 0) < (inverseRadius M).val at t
  rw [minus_zero, ← orient_mag d x.val, mag_of_nonneg p.le] at t
  change Beyond d M (rayRecip F d x)
  rw [ray_recip_orient]
  exact inverse_beyond d M p t

theorem reciprocal_at_infinity (F : OrderedFieldData.{u}) (d : Direction) :
    LimitTail (rayRecip F d) d 0 := by
  refine ⟨ray_unbounded F d, fun ε => ⟨inverseThreshold d ε, fun x h => ?_⟩⟩
  have p := ray_positive x
  change mag (rayRecip F d x - 0) < ε.val
  rw [minus_zero, ray_recip_orient, orient_mag, mag_of_nonneg (recip_pos p).le]
  exact reciprocal_lt ε.property p (beyond_threshold h)

end

end TratadoAnalisis.Chapter16
