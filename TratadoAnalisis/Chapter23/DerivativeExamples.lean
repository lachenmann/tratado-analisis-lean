import TratadoAnalisis.Chapter23.Differentiation
import TratadoAnalisis.Chapter23.Examples
import TratadoAnalisis.Chapter19.Rules

/-! §23.5.5–6. Constantes sin anclaje y cocientes con derivada fija en el origen. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Chapter19 Chapter20

def drifting (F : OrderedFieldData.{u}) : FunSeq (unitInterval F) := fun n => constFun _ (num F n)

theorem no_anchor (F : OrderedFieldData.{u}) :
    (∀ n, Cont (drifting F n)) ∧
    DerivativeSeq (drifting F) (fun _ => constFun _ 0) ∧
    UniformLimit (D := Chapter15.segment (0 : El F) 1) (fun _ => constFun _ 0) (constFun _ 0) ∧
    ∀ x, ¬ Converges (atPoint (drifting F) x) := by
  refine ⟨fun _ => continuous_const _ _, fun n p => deriv_const _ (segment_acc p.property) _,
    fun _ e => ⟨0, fun _ _ _ => ?_⟩, ?_⟩
  · change mag ((0 : El F)-0) < _
    rwa [sub_same, mag_zero]
  · rintro x ⟨_, k⟩
    obtain ⟨N, t⟩ := k.cauchy _ (pos_one F)
    have u := t (N+1) N (Nat.le_succ _) le_rfl
    change mag (num F (N+1) - num F N) < 1 at u
    have v : num F (N+1) - num F N = 1 := by
      apply plus_cancel (z := num F N)
      rw [minus_plus, num_add, num_one, plus_comm]
    rw [v, mag_one] at u
    exact lt_irrefl _ u

abbrev signedUnit (F : OrderedFieldData.{u}) := closedSegment (-1 : El F) 1

def denominator (F : OrderedFieldData.{u}) (n : Nat) : RFun (signedUnit F) :=
  let v := scaleFun (num F (n+1)) (inclusion (signedUnit F))
  addFun (constFun _ 1) (mulFun v v)

private theorem square_mag (x : El F) : mag x * mag x = x * x := by
  rcases comparable 0 x with p | p
  · rw [mag_of_nonneg p]
  · have e : mag x = -x := El.ext
      (AbstractCompleteness.AbsoluteValue.absolute_of_nonpositive F.laws (opp_spec x) (mag_spec x) p)
    rw [e, neg_times, times_neg, neg_neg_el]

theorem denominator_pos (n : Nat) (x : Point (signedUnit F)) : 0 < denominator F n x := by
  change 0 < 1 + ((num F (n+1)*x.val) * (num F (n+1)*x.val))
  rw [← square_mag]
  exact lt_of_lt_of_le (pos_one F) (add_bound _ (product_nn (mag_pos _) (mag_pos _)))

theorem denominator_domain (F : OrderedFieldData.{u}) (n : Nat) :
    signedUnit F ⊆ nonzeroDomain (denominator F n) :=
  fun x hx => ⟨hx, ne_of_gt (denominator_pos n ⟨x, hx⟩)⟩

def flatten (F : OrderedFieldData.{u}) : FunSeq (signedUnit F) :=
  fun n => restrictFun (quotientFun (inclusion _) (denominator F n)) (denominator_domain F n)

theorem flatten_cont (F : OrderedFieldData.{u}) (n : Nat) : Cont (flatten F n) := by
  have k := (continuous_inclusion (signedUnit F)).scale (num F (n+1))
  exact ((continuous_inclusion _).quotient ((continuous_const _ 1).add (k.mul k))).restrict _

theorem flatten_bound (n : Nat) (x : Point (signedUnit F)) :
    mag (flatten F n x) ≤ radius F n := by
  have t : flatten F n x * denominator F n x = x.val :=
    quotient_value (inclusion _) (denominator F n) ⟨_, denominator_domain F n x.property⟩
  have v : mag (flatten F n x) * denominator F n x = mag x.val := by
    have e := congrArg mag t
    rwa [mag_mul, mag_of_nonneg (denominator_pos n x).le] at e
  apply (Chapter12.scale _ _ (denominator_pos n x)).mp
  rw [v]
  apply (Chapter12.scale _ _ (numeral_pos F n)).mp
  rw [times_swap (radius F n), times_comm (radius F n), radius_cancel, one_times]
  let z := num F (n+1)*x.val
  have eq : mag z = mag x.val * num F (n+1) := by
    unfold z
    rw [mag_mul, mag_of_nonneg (numeral_pos F n).le, times_comm]
  rw [← eq]
  change mag z ≤ 1 + z*z
  rw [← square_mag]
  rcases comparable (mag z) 1 with h | h
  · exact le_trans h (add_bound _ (product_nn (mag_pos _) (mag_pos _)))
  · have k := mul_le_el h (mag_pos z)
    rw [one_times] at k
    rw [plus_comm]
    exact le_trans k (add_bound _ (pos_one F).le)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem flatten_uniform : UniformLimit (flatten F) (constFun _ 0) := by
  intro ε e
  obtain ⟨N, t⟩ := (radius_zero em C).below e
  refine ⟨N, fun n hn x => ?_⟩
  rw [constFun, minus_zero]
  exact lt_of_le_of_lt (flatten_bound n x) (t n hn)

include em in
theorem flatten_differentiable (n : Nat) (p : Point (signedUnit F))
    (hp : p.val ∈ derived (signedUnit F)) : DifferentiableAt (flatten F n) p := by
  have h := deriv_inclusion p hp
  have k := (deriv_const p hp 1).add em ((h.scale em (num F (n+1))).square em)
  have q := h.quotient em k (ne_of_gt (denominator_pos n p))
  exact ⟨_, q.restrict (denominator_domain F n) p.property hp⟩

def origin (F : OrderedFieldData.{u}) : Point (Chapter15.segment (-1 : El F) 1) :=
  ⟨0, by
    have t := sub_small (0 : El F) (pos_one F)
    change 0 + -1 < (0 : El F) at t
    rwa [zero_plus] at t, pos_one F⟩

def flattenDerivatives (F : OrderedFieldData.{u}) : FunSeq (Chapter15.segment (-1 : El F) 1) :=
  fun n x => derivative em (flatten_differentiable em n ⟨_, segment_sub x.property⟩
    (segment_acc x.property))

theorem flatten_derivative_seq (F : OrderedFieldData.{u}) :
    DerivativeSeq (flatten F) (flattenDerivatives em F) :=
  fun _ _ => derivative_spec em _

theorem derivative_origin (n : Nat) : flattenDerivatives em F n (origin F) = 1 := by
  let p : Point (signedUnit F) := ⟨0, segment_sub (origin F).property⟩
  have hp : p.val ∈ derived (signedUnit F) := segment_acc (origin F).property
  have h := deriv_inclusion p hp
  have k := (deriv_const p hp 1).add em ((h.scale em (num F (n+1))).square em)
  have z := denominator_pos n p
  have q := h.quotient em k (ne_of_gt z)
  have t := (flatten_derivative_seq em F n (origin F)).unique em
    (q.restrict (denominator_domain F n) p.property hp)
  have e : denominator F n p = 1 := by
    change 1 + (num F (n+1)*0)*(num F (n+1)*0) = 1
    rw [times_zero, times_zero, plus_zero]
  have r : recip (denominator F n p) (ne_of_gt z) = 1 := by
    apply times_cancel (ne_of_gt z)
    rw [inv_times, one_times, e]
  refine t.trans ?_
  change (1*denominator F n p - 0*_) * recip (denominator F n p) (ne_of_gt z) *
      recip (denominator F n p) (ne_of_gt z) = 1
  rw [r, zero_times, minus_zero, one_times, times_one, times_one, e]

theorem derivatives_not_uniform (F : OrderedFieldData.{u}) :
    ¬ atPoint (flattenDerivatives em F) (origin F) ⟶ᵣ 0 ∧
    ¬ UniformLimit (flattenDerivatives em F) (constFun _ 0) := by
  have h : ¬ atPoint (flattenDerivatives em F) (origin F) ⟶ᵣ 0 := by
    intro k
    have eq : atPoint (flattenDerivatives em F) (origin F) = constant 1 :=
      funext fun n => derivative_origin em n
    rw [eq] at k
    exact ne_of_gt (pos_one F) (limit_unique em (tends_constant 1) k)
  exact ⟨h, fun k => h (k.pointwise (origin F))⟩

end

end TratadoAnalisis.Chapter23
