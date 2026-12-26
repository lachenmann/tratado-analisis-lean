import TratadoAnalisis.Chapter16.Infinity

/-! §16.6.8. Reducción de ambas colas a una aproximación por la derecha en cero. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {x y a L M : El F}

variable {d : Direction}

/-- La identidad para la cola superior y la reflexión para la inferior. -/
def orient (d : Direction) (x : El F) : El F :=
  match d with
  | .pos => x
  | .neg => -x

theorem orient_twice (d : Direction) (x : El F) : orient d (orient d x) = x := by
  cases d with
  | pos => rfl
  | neg => exact neg_neg_el _

theorem orient_zero (d : Direction) (F : OrderedFieldData.{u}) :
    orient d (0 : El F) = 0 := by
  cases d with
  | pos => rfl
  | neg => exact (neg_eq (plus_zero _)).symm

theorem orient_mag (d : Direction) (x : El F) : mag (orient d x) = mag x := by
  cases d with
  | pos => rfl
  | neg => exact mag_neg _

theorem orient_mul (d : Direction) (x y : El F) :
    x * orient d y = orient d (x*y) := by
  cases d with
  | pos => rfl
  | neg => exact times_neg _ _

theorem beyond_iff : Beyond d x y ↔ orient d x < orient d y := by
  cases d with
  | pos => exact Iff.rfl
  | neg =>
    change y < x ↔ -x < -y
    rw [← sub_pos_iff, ← sub_pos_iff (-y) (-x)]
    change 0 < x + -y ↔ 0 < -y + - -x
    rw [neg_neg_el, plus_comm x]

theorem beyond_zero : Beyond d 0 x ↔ 0 < orient d x := by
  rw [beyond_iff, orient_zero]

theorem ray_ne_zero (h : Beyond d 0 x) : x ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ (beyond_iff.mp h)

theorem orient_upper (d : Direction) (x : El F) : orient d x < mag x + 1 := by
  have k := (sides (orient d x)).2
  rw [orient_mag] at k
  exact lt_of_le_of_lt k (lt_plus _ (pos_one F))

theorem upper_pos (x : El F) : 0 < mag x + 1 :=
  lt_of_le_of_lt (mag_pos x) (lt_plus _ (pos_one F))

theorem small_recip (hx : 0 < x) (hy : 0 < y) (k : x < recip y (ne_of_gt hy)) :
    y < recip x (ne_of_gt hx) := by
  have t := (scale_lt _ _ hy).mpr k
  rw [inv_times] at t
  apply (scale_lt _ _ hx).mp
  rw [inv_times, times_comm y]
  exact t

def inverseRadius (R : El F) : Rad F := ⟨_, recip_pos (upper_pos R)⟩

theorem inverse_beyond (d : Direction) (R : El F) (hx : 0 < x)
    (k : x < (inverseRadius R).val) :
    Beyond d R (orient d (recip x (ne_of_gt hx))) := by
  rw [beyond_iff, orient_twice]
  exact lt_trans (orient_upper d R) (small_recip hx (upper_pos R) k)

def inverseThreshold (d : Direction) (r : Rad F) :=
  orient d (recip r.val (ne_of_gt r.property))

theorem beyond_threshold {r : Rad F} (h : Beyond d (inverseThreshold d r) x) :
    recip r.val (ne_of_gt r.property) < orient d x := by
  rw [beyond_iff, inverseThreshold, orient_twice] at h
  exact h

/-- Las dos condiciones de producto son respectivamente t·x = 1 y t·x = −1.
En ambos casos el nuevo argumento es positivo. -/
def inverseDomain (D : Set (El F)) (d : Direction) : Set (El F) :=
  {t | 0 < t ∧ ∃ x ∈ D, Beyond d 0 x ∧ t * x = orient d 1}

theorem inverse_positive (h : x ∈ inverseDomain D d) : 0 < x := h.1

theorem inverse_formula (p : 0 < y) (h : y*x = orient d 1) :
    orient d (recip y (ne_of_gt p)) = x := by
  apply times_cancel (ne_of_gt p)
  rw [times_comm _ y, orient_mul, times_recip, times_comm x, h]

theorem inverse_mem (h : x ∈ inverseDomain D d) :
    orient d (recip x (ne_of_gt (inverse_positive h))) ∈ D := by
  obtain ⟨y, a, _, t⟩ := h.2
  rw [inverse_formula (inverse_positive h) t]
  exact a

def inversePoint (t : Point (inverseDomain D d)) : Point D :=
  ⟨_, inverse_mem t.property⟩

def invertArg (f : RFun D) (d : Direction) : RFun (inverseDomain D d) :=
  fun t => f (inversePoint t)

theorem inverse_small (r : Rad F) (x : Point D)
    (h : Beyond d (inverseThreshold d r) x.val) :
    ∃ t : Point (inverseDomain D d), t.val ∈ ball 0 r ∧ inversePoint t = x := by
  have p := lt_trans (recip_pos r.property) (beyond_threshold h)
  let t := recip (orient d x.val) (ne_of_gt p)
  have pt : 0 < t := recip_pos p
  have e : t * x.val = orient d 1 := by
    have k := congrArg (orient d) (inv_times (ne_of_gt p))
    rw [← orient_mul, orient_twice] at k
    exact k
  have m : t ∈ inverseDomain D d := ⟨pt, x.val, x.property, beyond_zero.mpr p, e⟩
  refine ⟨⟨t, m⟩, ?_, Subtype.ext (inverse_formula pt e)⟩
  change mag (t - 0) < r.val
  rw [minus_zero, mag_of_nonneg pt.le]
  exact reciprocal_lt r.property p (beyond_threshold h)

theorem inverse_acc (h : Unbounded D d) : (0 : El F) ∈ derived (inverseDomain D d) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨x, hx⟩ := h (inverseThreshold d r)
  obtain ⟨t, b, _⟩ := inverse_small r x hx
  exact ⟨t.val, t.property, ne_of_gt (inverse_positive t.property), b⟩

/-- El cambio de variable transporta cualquier condición sobre las imágenes. -/
theorem tail_iff_near (f : RFun D) (d : Direction) (P : El F → Prop) :
    AtTail D d (fun x => P (f x)) ↔
    Near (inverseDomain D d) 0 (fun t => P (invertArg f d t)) := by
  constructor
  · rintro ⟨R, h⟩
    refine ⟨inverseRadius R, fun t _ k => ?_⟩
    have p := inverse_positive t.property
    change mag (t.val - 0) < (inverseRadius R).val at k
    rw [minus_zero, mag_of_nonneg p.le] at k
    exact h (inversePoint t) (inverse_beyond d R p k)
  · rintro ⟨r, h⟩
    refine ⟨inverseThreshold d r, fun x k => ?_⟩
    obtain ⟨t, b, e⟩ := inverse_small r x k
    rw [← e]
    exact h t (ne_of_gt (inverse_positive t.property)) b

theorem limit_tail_iff_zero (f : RFun D) (h : Unbounded D d) (L : El F) :
    LimitTail f d L ↔ HasLimit (invertArg f d) 0 L := by
  have k (r : Rad F) := tail_iff_near f d (fun y => y ∈ ball L r)
  exact ⟨fun t => ⟨inverse_acc h, fun r => (k r).mp (t.2 r)⟩,
    fun t => ⟨h, fun r => (k r).mpr (t.2 r)⟩⟩

theorem infinite_tail_iff_zero (f : RFun D) (h : Unbounded D d) (e : Direction) :
    InfiniteTail f d e ↔ InfiniteAt (invertArg f d) 0 e := by
  have k (M : El F) := tail_iff_near f d (Beyond e M)
  exact ⟨fun t => ⟨inverse_acc h, fun M => (k M).mp (t.2 M)⟩,
    fun t => ⟨h, fun M => (k M).mpr (t.2 M)⟩⟩

end

end TratadoAnalisis.Chapter16
