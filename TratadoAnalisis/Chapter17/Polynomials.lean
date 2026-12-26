import TratadoAnalisis.Chapter17.Algebra

/-! §§17.5.1–4. Potencias, sumas finitas de monomios y cocientes en su dominio natural. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

/-- El índice superior m es una cota de grado. Los datos incluyen el término constante. -/
abbrev Coeffs (F : OrderedFieldData.{u}) (m : Nat) := (k : Nat) → k ≤ m → El F

variable {m n : Nat}

def powerFun (D : Set (El F)) (k : Nat) : RFun D := fun x => powers x.val k

def polyTerms (c : Coeffs F m) (x : El F) : RealSeq F :=
  fun k => if h : k ≤ m then c k h * powers x k else 0

theorem poly_term (c : Coeffs F m) (x : El F) (h : n ≤ m) :
    polyTerms c x n = c n h * powers x n := dif_pos h

theorem poly_tail (c : Coeffs F m) (x : El F) (h : m < n) :
    polyTerms c x n = 0 := dif_neg (Nat.not_le_of_gt h)

/-- Las sumas de §14.1 incluyen ambos extremos. -/
def polyPrefix (D : Set (El F)) (c : Coeffs F m) (k : Nat) : RFun D :=
  fun x => sums (polyTerms c x.val) k

def polynomial (c : Coeffs F m) : RFun (Set.univ : Set (El F)) :=
  polyPrefix Set.univ c m

def rationalFun (c : Coeffs F m) (d : Coeffs F n) :=
  quotientFun (polynomial c) (polynomial d)

theorem poly_zero (D : Set (El F)) (c : Coeffs F m) :
    polyPrefix D c 0 = constFun D (c 0 (Nat.zero_le _)) := by
  funext x
  change sums (polyTerms c x.val) 0 = _
  rw [sums_zero, poly_term c _ (Nat.zero_le _), power_zero, times_one]
  rfl

theorem poly_step (D : Set (El F)) (c : Coeffs F m) (k : Nat) (h : k+1 ≤ m) :
    polyPrefix D c (k+1) =
      addFun (polyPrefix D c k) (scaleFun (c (k+1) h) (powerFun D (k+1))) := by
  funext x
  change sums (polyTerms c x.val) (k+1) = _
  rw [sums_step, poly_term c _ h]
  rfl

theorem polynomial_constant (c : Coeffs F 0) :
    polynomial c = constFun Set.univ (c 0 le_rfl) := poly_zero _ c

theorem polynomial_restrict (D : Set (El F)) (c : Coeffs F m) :
    restrictFun (polynomial c) (Set.subset_univ D) = polyPrefix D c m := rfl

theorem continuous_power (D : Set (El F)) (k : Nat) : Cont (powerFun D k) := by
  induction k with
  | zero => exact continuous_const D 1
  | succ k ih => exact ih.mul (continuous_inclusion D)

theorem continuous_prefix (D : Set (El F)) (c : Coeffs F m) (k : Nat) (h : k ≤ m) :
    Cont (polyPrefix D c k) := by
  induction k with
  | zero => rw [poly_zero]; exact continuous_const _ _
  | succ k ih =>
    rw [poly_step D c k h]
    exact (ih (Nat.le_of_succ_le h)).add ((continuous_power D (k+1)).scale _)

theorem continuous_polynomial (c : Coeffs F m) : Cont (polynomial c) :=
  continuous_prefix _ c m le_rfl

theorem continuous_rational (c : Coeffs F m) (d : Coeffs F n) : Cont (rationalFun c d) :=
  (continuous_polynomial c).quotient (continuous_polynomial d)

theorem zero_denominator :
    nonzeroDomain (polynomial (F := F) (m := 0) (fun _ _ => 0)) = ∅ := by
  rw [polynomial_constant]
  exact nonzero_zero _

end

end TratadoAnalisis.Chapter17
