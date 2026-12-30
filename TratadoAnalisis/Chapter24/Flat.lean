import TratadoAnalisis.Chapter24.FlatLimit
import TratadoAnalisis.Chapter24.Growth

/-! §24.9.7. Una familia cerrada bajo derivación da suavidad por recursión, sin elegir derivadas. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

abbrev LineSeq (F : OrderedFieldData.{u}) := FunSeq (Set.univ : Set (El F))

/-- Operador que envía cada término φ(x)zⁿ a 2φ(x)zⁿ⁺³ − nφ(x)zⁿ⁺¹, con z = 1/x. -/
def flatOp (g : LineSeq F) : LineSeq F := fun n =>
  subFun (addFun (g (n+3)) (g (n+3))) (scaleFun (num F n) (g (n+1)))

def flatIter (g : LineSeq F) : Nat → LineSeq F
  | 0 => g
  | k+1 => flatOp (flatIter g k)

theorem flatOp_zero {g : LineSeq F} {x : LinePoint F} (h : ∀ n, g n x = 0) :
    ∀ n, flatOp g n x = 0 := by
  intro n
  change g (n+3) x + g (n+3) x - num F n * g (n+1) x = 0
  rw [h, h, plus_zero, times_zero, sub_same]

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
variable {x : LinePoint F}
include em

theorem flatOp_deriv {f g : LineSeq F} (h : ∀ n, Deriv (f n) x (g n x)) (n : Nat) :
    Deriv (flatOp f n) x (flatOp g n x) :=
  ((h (n+3)).add em (h (n+3))).sub em ((h (n+1)).scale em _)

include C

theorem flatOp_succ (n : Nat) (x : LinePoint F) :
    flatOp (flatTerm em C) (n+1) x = flatOp (flatTerm em C) n x * invLine em F x +
      flatTerm em C n x * (-(invLine em F x * invLine em F x)) := by
  let f := flatTerm em C
  let z := invLine em F x
  change f (n+4) x + f (n+4) x - num F (n+1) * f (n+2) x =
    (f (n+3) x + f (n+3) x - num F n * f (n+1) x) * z + f n x * (-(z*z))
  have e (k : Nat) : f k x * z = f (k+1) x := (flat_step em C k x).symm
  rw [num_add, num_one, plus_times, one_times, minus_times, plus_times, e,
    times_assoc (num F n), e, times_neg, ← times_assoc (f n x), e, e]
  exact (show ∀ a b c : El F, a - (b+c) = a-b + -c from fun a b c => by
    apply plus_cancel (z := b+c)
    rw [minus_plus, plus_four, minus_plus, opp_plus, plus_zero]) _ _ _

theorem flat_term_deriv (n : Nat) (x : LinePoint F) :
    Deriv (flatTerm em C n) x (flatOp (flatTerm em C) n x) := by
  rcases split_lt em 0 x.val with h | h
  · induction n with
    | zero =>
      rw [flat_start]
      have k : flatOp (flatTerm em C) 0 x = flatTerm em C 3 x + flatTerm em C 3 x := by
        change _ + _ - num F 0 * flatTerm em C 1 x = _
        rw [num_zero, zero_times, minus_zero]
      rw [k]
      exact flat_deriv_pos em C h
    | succ n ih =>
      rw [flatOp_succ]
      have t := ih.mul em (invLine_deriv em h)
      rw [show flatTerm em C (n+1) = mulFun (flatTerm em C n) (invLine em F) from
        funext fun y => flat_step em C n y]
      exact t
  · rw [flatOp_zero (flat_term_zero em C h)]
    rcases em (x.val = 0) with e | e
    · exact flat_term_origin em C e n
    obtain ⟨r, t⟩ := open_below _ _ (lt_of_le_of_ne h e)
    exact (deriv_const x (whole_acc _) 0).congr
      ⟨r, fun z _ b => (flat_term_zero em C (show z.val < 0 from t b).le n).symm⟩
      (flat_term_zero em C h n).symm

def flatFamily : LineSeq F := fun k => flatIter (flatTerm em C) k 0

theorem flat_chain : SmoothChain (flatFamily em C) := by
  intro k x
  suffices t : ∀ n, Deriv (flatIter (flatTerm em C) k n) x
      (flatIter (flatTerm em C) (k+1) n x) from t 0
  induction k with
  | zero => exact fun n => flat_term_deriv em C n x
  | succ k ih => exact flatOp_deriv em ih

theorem flat_family_start : flatFamily em C 0 = flat em C := flat_start em C

theorem flat_smooth : InfinitelyDifferentiable (flat em C) :=
  ⟨flatFamily em C, flat_chain em C, flat_family_start em C⟩

theorem flat_vanishes (k : Nat) : flatFamily em C k ⟨0, trivial⟩ = 0 := by
  suffices t : ∀ n, flatIter (flatTerm em C) k n ⟨0, trivial⟩ = 0 from t 0
  induction k with
  | zero => exact flat_term_zero em C (x := ⟨0, trivial⟩) le_rfl
  | succ k ih => exact flatOp_zero ih

theorem flat_coefficients :
    taylorSeq (flatFamily em C) ⟨0, trivial⟩ = constant 0 := by
  funext n
  rw [taylorSeq, flat_vanishes, zero_times]
  rfl

omit em C in
theorem zero_sums (x : El F) : SumsTo (fun n => (0 : El F) * powers x n) 0 := by
  have e : ∀ n, sums (fun j => (0 : El F) * powers x j) n = 0 := by
    intro n
    induction n with
    | zero => exact zero_times _
    | succ n ih => rw [sums_step, ih, zero_times, plus_zero]
  rw [SumsTo, show sums (fun j => (0 : El F) * powers x j) = constant 0 from funext e]
  exact tends_constant _

theorem flat_taylor :
    InfiniteRadius (taylorSeq (flatFamily em C) ⟨0, trivial⟩) ∧
      ∀ x, SumsTo (term (taylorSeq (flatFamily em C) ⟨0, trivial⟩) 0 x) 0 := by
  rw [flat_coefficients]
  exact ⟨fun t => ⟨t+1, lt_of_lt_of_le (lt_plus t (pos_one F)) (sides _).2, 0, zero_sums _⟩,
    fun x => zero_sums (x-0)⟩

theorem flat_not_analytic : ¬ AnalyticAt (flat em C) ⟨0, trivial⟩ := by
  rw [← flat_family_start em C]
  rintro ⟨A, δ, h⟩
  have e := represented_coeffs em C (flat_chain em C) h
  have b : half δ.val ∈ ball 0 δ := by
    change mag (half δ.val - 0) < δ.val
    rw [minus_zero, mag_of_nonneg (half_pos δ.property).le]
    exact half_lt δ.property
  have k := h.2.2 ⟨half δ.val, trivial⟩ b
  rw [← e, flat_family_start] at k
  have z := limit_unique em k ((flat_taylor em C).2 (half δ.val))
  exact ne_of_gt (flat_pos em C (x := ⟨half δ.val, trivial⟩) (half_pos δ.property)) z

end

end TratadoAnalisis.Chapter24
