import TratadoAnalisis.Chapter24.Analytic
import TratadoAnalisis.Chapter19.Rules

/-! §24.9.6. Serie auxiliar entera construida por la prueba de razón. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

abbrev LineFun (F : OrderedFieldData.{u}) := RFun (Set.univ : Set (El F))
abbrev LinePoint (F : OrderedFieldData.{u}) := Point (Set.univ : Set (El F))

theorem invFac_fixed (F : OrderedFieldData.{u}) : formalDeriv (invFac F) = invFac F := by
  funext n
  rw [formalDeriv, times_comm, invFac_step]

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em C

theorem invFac_positive_series (h : 0 < a) :
    Summable (fun n => invFac F n * powers a n) := by
  let u : RealSeq F := fun n => invFac F n * powers a n
  have p (n : Nat) : 0 < u n := mul_pos_el (invFac_pos F n) (power_pos h n)
  have e (n : Nat) : u (n+1) = a * radius F n * u n := by
    apply times_cancel (ne_of_gt (numeral_pos F n))
    rw [times_swap (a * radius F n), radius, div_cancel]
    change invFac F (n+1) * powers a (n+1) * num F (n+1) = a * (invFac F n * powers a n)
    rw [times_swap, invFac_step, power_step, ← times_assoc, times_comm]
  have z := (radius_zero em C).const_mul a
  rw [times_zero] at z
  have t := half_pos (pos_one F)
  obtain ⟨N, k⟩ := z.below t
  let q := half (1 : El F)
  let b := u N * recip _ (ne_of_gt (power_pos t N))
  have l : Summable (powers q) := (geometric_iff em C).mpr
    (by rw [mag_of_nonneg t.le]; exact half_lt (pos_one F))
  apply compare_eventual em C (a := u) (fun n => (p n).le) _ (scale_series l b)
  refine ⟨N, fun n hn => ?_⟩
  change u n ≤ b * powers q n
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq (div_cancel (u N) (ne_of_gt (power_pos t N))).symm
  | succ n hn ih =>
    rw [e, power_step q n, ← times_assoc b, times_comm (a * radius F n)]
    exact le_trans (mul_left (k n hn).le (p n).le) (mul_le_el ih t.le)

theorem invFac_entire : InfiniteRadius (invFac F) := by
  intro t
  let a := mag t + 1
  have k : mag t < a := lt_plus _ (pos_one F)
  exact ⟨a, lt_of_lt_of_le (lt_of_le_of_lt (sides t).2 k) (sides _).2,
    invFac_positive_series em C (lt_of_le_of_lt (mag_pos _) k)⟩

theorem invFac_domain : (Set.univ : Set (El F)) ⊆ convergence (invFac F) 0 :=
  radial_convergence em C fun _ _ => invFac_entire em C _

def auxExp : LineFun F := restrictFun (powerSum em (invFac F) 0) (invFac_domain em C)

theorem auxExp_sum (p : LinePoint F) :
    SumsTo (term (invFac F) 0 p.val) (auxExp em C p) :=
  powerSum_spec em (invFac F) 0 ⟨_, invFac_domain em C p.property⟩

theorem auxExp_deriv (p : LinePoint F) : Deriv (auxExp em C) p (auxExp em C p) := by
  exact power_deriv em C (g := auxExp em C) (open_all F) (fun _ _ => invFac_entire em C _)
    (auxExp_sum em C) (by rw [invFac_fixed]; exact auxExp_sum em C) p

theorem auxExp_bound {x : LinePoint F} (hx : 0 ≤ x.val) (n : Nat) :
    invFac F n * powers x.val n ≤ auxExp em C x := by
  let u := term (invFac F) 0 x.val
  have e (j : Nat) : u j = invFac F j * powers x.val j := by
    change invFac F j * powers (x.val-0) j = _
    rw [minus_zero]
  have h : Nonneg u := by
    intro j
    rw [e]
    have t := mul_left (power_nn hx j) (invFac_pos F j).le
    rwa [times_zero] at t
  have k : u n ≤ sums u n := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      rw [sums_step, plus_comm]
      exact add_bound _ (sums_nn h n)
  rw [← e]
  exact limit_order em (tends_constant _) (auxExp_sum em C x)
    ⟨n, fun _ t => le_trans k (rising_sums h t)⟩

theorem auxExp_one {x : LinePoint F} (hx : 0 ≤ x.val) : 1 ≤ auxExp em C x := by
  have k := auxExp_bound em C hx 0
  rwa [invFac_zero, power_zero, one_times] at k

end

end TratadoAnalisis.Chapter24
