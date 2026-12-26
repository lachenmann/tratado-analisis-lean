import TratadoAnalisis.Chapter17.Polynomials
import TratadoAnalisis.Chapter17.Counterexamples

/-! §§17.5.3–4. Dos ejemplos por sus coeficientes. Cancelar un factor
del cociente conserva los valores y deja intacto el dominio de partida. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16
open Foundations.FunctionTriple

noncomputable section

variable {F : OrderedFieldData.{u}}

/-- Coeficientes en orden creciente de grado para x² − c. -/
def quadraticCoeffs (c : El F) : Coeffs F 2
  | 0, _ => -c
  | 1, _ => 0
  | _, _ => 1

/-- Coeficientes en orden creciente de grado para x + c. -/
def linearCoeffs (c : El F) : Coeffs F 1
  | 0, _ => c
  | _, _ => 1

theorem quadratic_value (c : El F) (x : Point (Set.univ : Set (El F))) :
    polynomial (quadraticCoeffs c) x = x.val * x.val - c := by
  rw [polynomial, poly_step _ _ 1 le_rfl, poly_step _ _ 0 (Nat.le_succ 1), poly_zero]
  change -c + 0 * powers x.val 1 + 1 * (1 * x.val * x.val) = _
  rw [zero_times, plus_zero, one_times, one_times, plus_comm]
  rfl

theorem linear_value (c : El F) (x : Point (Set.univ : Set (El F))) :
    polynomial (linearCoeffs c) x = x.val + c := by
  rw [polynomial, poly_step _ _ 0 le_rfl, poly_zero]
  change c + 1 * (1 * x.val) = _
  rw [one_times, one_times, plus_comm]

theorem square_minus_two (F : OrderedFieldData.{u}) :
    Cont (D := Set.univ) (fun x => x.val * x.val - num F 2) := by
  have e : polynomial (quadraticCoeffs (num F 2)) = fun x => x.val * x.val - num F 2 :=
    funext (quadratic_value _)
  rw [← e]
  exact continuous_polynomial _

/-- (x² − 1)/(x − 1), con el dominio determinado por el denominador. -/
def puncturedQuotient (F : OrderedFieldData.{u}) :=
  rationalFun (quadraticCoeffs (1 : El F)) (linearCoeffs (-1))

theorem punctured_domain (F : OrderedFieldData.{u}) :
    nonzeroDomain (polynomial (linearCoeffs (-1 : El F))) = ({1} : Set (El F))ᶜ := by
  apply Set.ext
  intro x
  rw [mem_nonzero (Set.mem_univ x), linear_value]
  change x - 1 ≠ 0 ↔ x ≠ 1
  constructor
  · rintro k rfl
    exact k (sub_same _)
  · intro k h
    have t := minus_plus x 1
    rw [h, zero_plus] at t
    exact k t.symm

theorem punctured_value (x : Point (nonzeroDomain (polynomial (linearCoeffs (-1 : El F))))) :
    puncturedQuotient F x = x.val + 1 := by
  let d := polynomial (linearCoeffs (-1 : El F))
  let n := polynomial (quadraticCoeffs (1 : El F))
  let y : Point (Set.univ : Set (El F)) := ⟨x.val, trivial⟩
  apply times_cancel (nonzero_value d x)
  rw [show puncturedQuotient F = quotientFun n d from rfl, quotient_value]
  change polynomial (quadraticCoeffs (1 : El F)) y = (y.val + 1) * polynomial (linearCoeffs (-1)) y
  rw [quadratic_value, linear_value, times_comm (y.val + 1)]
  change y.val * y.val - 1 = (y.val - 1) * (y.val + 1)
  rw [← diff_squares, times_one]

theorem continuous_punctured (F : OrderedFieldData.{u}) : Cont (puncturedQuotient F) :=
  continuous_rational _ _

/-- El polinomio x+1 es continuo en 1 y su triple difiere del del cociente. -/
theorem cancellation_distinct (F : OrderedFieldData.{u}) :
    ContAt (polynomial (linearCoeffs (1 : El F))) ⟨1, trivial⟩ ∧
    funTriple (puncturedQuotient F) ≠ funTriple (polynomial (linearCoeffs (1 : El F))) := by
  refine ⟨continuous_polynomial _ _, fun h => ?_⟩
  obtain ⟨_, h₁, _⟩ := funTriple_function (puncturedQuotient F)
  obtain ⟨_, h₂, _⟩ := funTriple_function (polynomial (linearCoeffs (1 : El F)))
  have t := encode_injective (functionTriple_eq_iff.mp (h₁.symm.trans (h.trans h₂))).1
  rw [punctured_domain] at t
  have k : (1 : El F) ∈ ({1} : Set (El F))ᶜ := t.symm ▸ Set.mem_univ _
  exact k rfl

end

end TratadoAnalisis.Chapter17
