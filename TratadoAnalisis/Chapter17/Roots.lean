import TratadoAnalisis.Chapter17.Algebra
import TratadoAnalisis.Chapter14.RootMap

/-! §§17.5.5–7 y 17.6.6. Separación de potencias y raíces no negativas. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {x y a L M : El F}

private theorem power_sub_lower (hy : 0 ≤ y) (h : y ≤ x) (n : Nat) :
    powers (x-y) (n+1) ≤ powers x (n+1) - powers y (n+1) := by
  have p := (sub_nonneg_iff _ _).mpr h
  have l : x-y ≤ x := (sub_le_iff _ _ _).mpr (add_bound x hy)
  induction n with
  | zero => rw [power_step, power_step, power_step, power_zero, power_zero, power_zero,
      one_times, one_times, one_times]
  | succ n ih =>
    have t := mul_le_el ih (le_trans hy h)
    have k := mul_left l (power_nn p (n+1))
    have b := product_nn (power_nn hy (n+1)) p
    rw [power_step x (n+1), power_step y (n+1), power_step (x-y) (n+1),
      ← sub_chain (powers x (n+1) * x) (powers y (n+1) * x) _, times_comm (powers x (n+1)),
      times_comm (powers y (n+1)) x, ← times_minus, times_comm x,
      times_comm x (powers y (n+1)), ← times_minus]
    exact le_trans (le_trans k t) (add_bound _ b)

private theorem power_sep_le (hy : 0 ≤ y) (h : y ≤ x) (n : Nat) :
    powers (mag (x-y)) (n+1) ≤ mag (powers x (n+1) - powers y (n+1)) := by
  rw [mag_of_nonneg ((sub_nonneg_iff _ _).mpr h)]
  exact le_trans (power_sub_lower hy h n) (sides _).2

/-- §17.5.5. Separación de potencias para todo índice positivo n+1. -/
theorem power_separation (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    powers (mag (x-y)) (n+1) ≤ mag (powers x (n+1) - powers y (n+1)) := by
  rcases comparable y x with h | h
  · exact power_sep_le hy h n
  · rw [dist_symm x y, dist_symm (powers x _) (powers y _)]
    exact power_sep_le hx h n

def nonnegativeRay (F : OrderedFieldData.{u}) := {x : El F | 0 ≤ x}

theorem nonnegative_encode (F : OrderedFieldData.{u}) :
    encode (nonnegativeRay F) = nonnegativeSet F := by
  apply ZFSet.ext
  intro v
  constructor
  · intro h
    obtain ⟨x, a, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact ZFSet.mem_sep.mpr ⟨x.mem, a⟩
  · intro h
    obtain ⟨m, a⟩ := ZFSet.mem_sep.mp h
    exact ZFSet.mem_sep.mpr ⟨m, ⟨v,m⟩, a, rfl⟩

def rootRadius (ε : Rad F) (n : Nat) : Rad F :=
  ⟨powers ε.val (n+1), power_pos ε.property (n+1)⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

/-- Se fija el índice n+1 de la función construida en §14.9. -/
def rootFun (n : Nat) : RFun (nonnegativeRay F) :=
  fun x => root em C x.property n

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

theorem rootFun_value (n : Nat) (x : Point (nonnegativeRay F)) :
    FunctionValue (rootDomain F) F.S (rootMap em C)
      (ZFSet.pair (natEncode (n+1)) x.val.val) (rootFun em C n x).val :=
  root_value em C x.property n

theorem rootFun_spec (n : Nat) (x : Point (nonnegativeRay F)) :
    0 ≤ rootFun em C n x ∧ powers (rootFun em C n x) (n+1) = x.val :=
  root_spec em C x.property n

/-- El mismo radio ε^(n+1) sirve en todo el dominio, incluido el extremo 0. -/
theorem root_modulus (n : Nat) (ε : Rad F) (x y : Point (nonnegativeRay F))
    (h : x.val ∈ ball y.val (rootRadius ε n)) :
    rootFun em C n x ∈ ball (rootFun em C n y) ε := by
  obtain ⟨p, ex⟩ := rootFun_spec em C n x
  obtain ⟨q, ey⟩ := rootFun_spec em C n y
  have t := power_separation p q n
  rw [ex, ey] at t
  have k := lt_of_le_of_lt t (show mag (x.val-y.val) < powers ε.val (n+1) from h)
  change mag (rootFun em C n x - rootFun em C n y) < ε.val
  exact lt_iff_le_not_ge.mpr ⟨power_reflect em ε.property.le k.le,
    fun e => not_lt_of_ge (power_le ε.property.le e _) k⟩

/-- §17.6.6. Continuidad uniforme en la semirrecta no negativa. -/
theorem uniform_root (n : Nat) : Uniform (rootFun em C n) :=
  fun ε => ⟨rootRadius ε n, root_modulus em C n ε⟩

/-- §17.5.6. Continuidad relativa, incluso en cero. -/
theorem continuous_root (n : Nat) : Cont (rootFun em C n) :=
  (uniform_root em C n).cont

/-- §17.5.7. El dominio efectivo exige que g tome un valor no negativo. -/
theorem continuous_radical (n : Nat) {g : RFun D} (hg : Cont g) :
    Cont (composeFun (rootFun em C n) g) :=
  hg.compose (continuous_root em C n)

/-- Radicando del ejemplo de §17.5.7, antes de restringir su dominio. -/
def circleRadicand (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) :=
  fun x => 1 - x.val * x.val

private theorem mag_square (x : El F) : mag x * mag x = x * x := by
  rcases comparable 0 x with p | p
  · rw [mag_of_nonneg p]
  · have e : mag x = -x := El.ext
      (AbstractCompleteness.AbsoluteValue.absolute_of_nonpositive F.laws (opp_spec x) (mag_spec x) p)
    rw [e, neg_times, times_neg, neg_neg_el]

theorem semicircle_domain (F : OrderedFieldData.{u}) :
    effective (circleRadicand F) (nonnegativeRay F) = closedSegment (-1) 1 := by
  apply Set.ext
  intro x
  change (∃ _ : x ∈ (Set.univ : Set (El F)), 0 ≤ 1 - x*x) ↔ -1 ≤ x ∧ x ≤ 1
  rw [← mag_le]
  constructor
  · rintro ⟨_, h⟩
    rcases comparable (mag x) 1 with a | a
    · exact a
    · have t := mul_le_el a (mag_pos x)
      rw [one_times, mag_square] at t
      exact le_trans t ((sub_nonneg_iff _ _).mp h)
  · intro h
    have t := mul_le_el h (mag_pos x)
    rw [mag_square, one_times] at t
    exact ⟨trivial, (sub_nonneg_iff _ _).mpr (le_trans t h)⟩

/-- La raíz de 1 − x² es continua precisamente sobre el dominio [-1,1]. -/
theorem continuous_semicircle : Cont (composeFun (rootFun em C 1) (circleRadicand F)) := by
  have t := continuous_inclusion (Set.univ : Set (El F))
  exact continuous_radical em C 1 ((continuous_const Set.univ (1 : El F)).sub (t.mul t))

end

end TratadoAnalisis.Chapter17
