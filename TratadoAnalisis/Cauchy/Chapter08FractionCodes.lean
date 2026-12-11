import TratadoAnalisis.Cauchy.Bisection
import TratadoAnalisis.Rationals.ExecutableTrichotomy
import TratadoAnalisis.Rationals.PositiveProducts

/-! Aritmética de nombres racionales para la bisección y sus módulos. -/

namespace TratadoAnalisis.Cauchy.Chapter08FractionCodes

universe u

open TratadoAnalisis.Cauchy.Bisection (Midpoint)
open TratadoAnalisis.Integers.Algebra (IntAdd IntMul)
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Recursion (mem_cartesianProductFoundational)
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Division (RatDiv)
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.Field (RatInv ratInvGraph_classes)
open TratadoAnalisis.Rationals.IntegerPrep
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo (ratTwoTA)
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.NatEmbedding (natRational)
open TratadoAnalisis.Rationals.PositiveProducts (ratMul_one_left_rel)

private def addIntCodes (p q : Nat × Nat) : Nat × Nat :=
  (p.1 + q.1, p.2 + q.2)

private theorem mulIntCodes_den_ne (p q : Nat × Nat)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) : (mulIntCodes p q).1 ≠ (mulIntCodes p q).2 := by
  have hp' : (p.1 : Int) - p.2 ≠ 0 := by omega
  have hq' : (q.1 : Int) - q.2 ≠ 0 := by omega
  have hm : ((mulIntCodes p q).1 : Int) - (mulIntCodes p q).2 =
      ((p.1 : Int) - p.2) * ((q.1 : Int) - q.2) := by
    simp only [mulIntCodes, Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
    omega
  intro he
  apply Int.mul_ne_zero hp' hq'
  rw [← hm, he, Int.sub_self]

/-- El nombre `n/1` del numeral natural. -/
def fractionOfNat (n : Nat) : FractionCodes := ⟨(n, 0), (1, 0), by decide⟩

/-- El nombre `1/2^n` de la anchura diádica. -/
def dyadicFraction (n : Nat) : FractionCodes := ⟨(1, 0), (2^n, 0), by
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))⟩

/-- Suma por productos cruzados. -/
def addFractionCodes (p q : FractionCodes) : FractionCodes :=
  ⟨addIntCodes (mulIntCodes p.num q.den) (mulIntCodes p.den q.num),
    mulIntCodes p.den q.den, mulIntCodes_den_ne p.den q.den p.den_ne q.den_ne⟩

/-- Producto de numeradores y de denominadores. -/
def mulFractionCodes (p q : FractionCodes) : FractionCodes :=
  ⟨mulIntCodes p.num q.num, mulIntCodes p.den q.den,
    mulIntCodes_den_ne p.den q.den p.den_ne q.den_ne⟩

def negFractionCodes (p : FractionCodes) : FractionCodes :=
  ⟨p.num.swap, p.den, p.den_ne⟩

def halfFractionCodes (p : FractionCodes) : FractionCodes :=
  mulFractionCodes p (dyadicFraction 1)

def midpointFractionCodes (p q : FractionCodes) : FractionCodes :=
  halfFractionCodes (addFractionCodes p q)

private theorem intCode_mem (p : Nat × Nat) : intClassOfCodes.{u} p ∈ integersTA :=
  intClass_mem_integersTA (mem_cartesianProductFoundational.mpr
    ⟨natEncode_mem_omegaTA p.1, natEncode_mem_omegaTA p.2⟩)

private theorem intCode_nonzero (p : Nat × Nat) (hp : p.1 ≠ p.2) :
    intClassOfCodes.{u} p ∈ intNonzeroTA := by
  refine mem_intNonzeroTA_iff.mpr ⟨intCode_mem p, fun he => hp ?_⟩
  have he' := (TA_PRO_00038_natEncode_class_eq_iff p.1 p.2 0 0).mp he
  simpa only [Nat.add_zero] using he'

private theorem mulIntCodes_value (p q : Nat × Nat) :
    IntMul (intClassOfCodes.{u} p) (intClassOfCodes q) (intClassOfCodes (mulIntCodes p q)) :=
  intMulGraph_natEncode_classes p.1 p.2 q.1 q.2

private theorem addIntCodes_value (p q : Nat × Nat) :
    IntAdd (intClassOfCodes.{u} p) (intClassOfCodes q) (intClassOfCodes (addIntCodes p q)) :=
  intAddGraph_natEncode_classes p.1 p.2 q.1 q.2

theorem ratClassOfCodes_fractionOfNat (n : Nat) :
    ratClassOfCodes.{u} (fractionOfNat n) = natRational (natEncode n) := rfl

theorem ratClassOfCodes_zero : ratClassOfCodes.{u} (fractionOfNat 0) = ratZero := rfl

theorem ratClassOfCodes_one : ratClassOfCodes.{u} (fractionOfNat 1) = ratOne := rfl

theorem ratClassOfCodes_two : ratClassOfCodes.{u} (fractionOfNat 2) = ratTwoTA := rfl

theorem addFractionCodes_spec (p q : FractionCodes) :
    RatAdd (ratClassOfCodes.{u} p) (ratClassOfCodes q) (ratClassOfCodes (addFractionCodes p q)) :=
  ratAddGraph_classes (intCode_mem p.num) (intCode_nonzero p.den p.den_ne)
    (intCode_mem q.num) (intCode_nonzero q.den q.den_ne)
    (mulIntCodes_value p.num q.den) (mulIntCodes_value p.den q.num)
    (addIntCodes_value _ _) (mulIntCodes_value p.den q.den)

theorem mulFractionCodes_spec (p q : FractionCodes) :
    RatMul (ratClassOfCodes.{u} p) (ratClassOfCodes q) (ratClassOfCodes (mulFractionCodes p q)) :=
  ratMulGraph_classes (intCode_mem p.num) (intCode_nonzero p.den p.den_ne)
    (intCode_mem q.num) (intCode_nonzero q.den q.den_ne)
    (mulIntCodes_value p.num q.num) (mulIntCodes_value p.den q.den)

theorem negFractionCodes_spec (p : FractionCodes) :
    RatNeg (ratClassOfCodes.{u} p) (ratClassOfCodes (negFractionCodes p)) :=
  ratNegGraph_classes (intCode_mem p.num) (intCode_nonzero p.den p.den_ne)
    (intNegGraph_natEncode_class p.num.1 p.num.2)

private theorem dyadicFraction_inv (n : Nat) :
    RatInv (natRational (natEncode (2^n) : ZFSet.{u})) (ratClassOfCodes (dyadicFraction n)) :=
  ratInvGraph_classes (intCode_nonzero (2^n, 0) (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    intOne_mem_intNonzeroTA

theorem dyadicFraction_spec (n : Nat) :
    RatDiv (ratOne : ZFSet.{u}) (natRational (natEncode (2^n))) (ratClassOfCodes (dyadicFraction n)) :=
  ⟨_, dyadicFraction_inv n, ratMul_one_left_rel (ratClassOfCodes_mem (dyadicFraction n))⟩

theorem halfFractionCodes_spec (p : FractionCodes) :
    RatDiv (ratClassOfCodes.{u} p) ratTwoTA (ratClassOfCodes (halfFractionCodes p)) :=
  ⟨_, dyadicFraction_inv 1, mulFractionCodes_spec p (dyadicFraction 1)⟩

theorem midpointFractionCodes_spec (p q : FractionCodes) :
    Midpoint (ratClassOfCodes.{u} p) (ratClassOfCodes q)
      (ratClassOfCodes (midpointFractionCodes p q)) :=
  ⟨_, addFractionCodes_spec p q, halfFractionCodes_spec (addFractionCodes p q)⟩

end TratadoAnalisis.Cauchy.Chapter08FractionCodes
