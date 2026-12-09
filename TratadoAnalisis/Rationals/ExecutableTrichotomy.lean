import TratadoAnalisis.Integers.Trichotomy
import TratadoAnalisis.Rationals.TotalOrder

/-!
# Tricotomía ejecutable de los racionales

TA-PRO-00172 (§3.7.6), TA-PRF-00349. Las fracciones de entrada se dan
por códigos finitos de enteros. Se corrige el signo del denominador
antes de formar los productos cruzados. No se eligen representantes
de elementos arbitrarios de ZFSet para ejecutar el comparador.
-/

namespace TratadoAnalisis.Rationals.ExecutableTrichotomy

universe u

open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Recursion (mem_cartesianProductFoundational)
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations (intZero)
open TratadoAnalisis.Integers.Multiplication (intMulGraph_natEncode_classes)
open TratadoAnalisis.Integers.Algebra (IntMul IntMul_unique exists_natEncode_intClass_of_mem)
open TratadoAnalisis.Integers.Order (TA_PRO_00048_intLE_natEncode_classes_iff)
open TratadoAnalisis.Integers.Trichotomy
open TratadoAnalisis.Rationals.IntegerPrep
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Algebra (exists_ratClass_pair_of_mem)
open TratadoAnalisis.Rationals.OrderPrep (IntLT)
open TratadoAnalisis.Rationals.TotalOrder

/-- Numerador y denominador como diferencias de naturales.
El denominador no representa el entero cero, pero puede ser negativo. -/
structure FractionCodes where
  num : Nat × Nat
  den : Nat × Nat
  den_ne : den.1 ≠ den.2

/-- Producto de diferencias formales, sin normalizar los enteros. -/
def mulIntCodes (p q : Nat × Nat) : Nat × Nat :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Se cambia el signo de ambos enteros si el denominador es negativo. -/
def normalizeDenominator (p : FractionCodes) : FractionCodes :=
  if p.den.1 < p.den.2 then ⟨p.num.swap, p.den.swap, Ne.symm p.den_ne⟩ else p

/-- Comparación ejecutable de fracciones finitas con denominadores no nulos. -/
def compareRatCodes (p q : FractionCodes) : Ordering :=
  let p' := normalizeDenominator p
  let q' := normalizeDenominator q
  compareIntCodes (mulIntCodes p'.num q'.den) (mulIntCodes q'.num p'.den)

def ratPairOfCodes (p : FractionCodes) : ZFSet.{u} :=
  ZFSet.pair (intClassOfCodes p.num) (intClassOfCodes p.den)

def ratClassOfCodes (p : FractionCodes) : ZFSet.{u} :=
  ratClass (ratPairOfCodes p)

/-- Las tres alternativas respecto del orden del tratado. -/
def RatComparisonHolds (x y : ZFSet.{u}) : Ordering → Prop
  | .lt => RatLT x y
  | .eq => x = y
  | .gt => RatLT y x

private theorem intClass_mem (p : Nat × Nat) : intClassOfCodes.{u} p ∈ integersTA :=
  intClass_mem_integersTA (mem_cartesianProductFoundational.mpr
    ⟨natEncode_mem_omegaTA p.1, natEncode_mem_omegaTA p.2⟩)

private theorem intClass_eq_zero_iff (p : Nat × Nat) :
    intClassOfCodes.{u} p = intZero ↔ p.1 = p.2 := by
  have h : intClassOfCodes.{u} p = intZero ↔ p.1 + 0 = p.2 + 0 :=
    TA_PRO_00038_natEncode_class_eq_iff p.1 p.2 0 0
  simpa only [Nat.add_zero] using h

private theorem den_mem_nonzero (p : FractionCodes) :
    intClassOfCodes.{u} p.den ∈ intNonzeroTA :=
  mem_intNonzeroTA_iff.mpr
    ⟨intClass_mem p.den, fun h => p.den_ne ((intClass_eq_zero_iff p.den).mp h)⟩

private theorem ratPair_mem (p : FractionCodes) : ratPairOfCodes.{u} p ∈ ratDomain :=
  mem_ratDomain_iff.mpr ⟨_, _, intClass_mem p.num, den_mem_nonzero p, rfl⟩

theorem ratClassOfCodes_mem (p : FractionCodes) : ratClassOfCodes.{u} p ∈ rationalsTA :=
  ratClass_mem_rationalsTA (ratPair_mem p)

private theorem mulIntCodes_value (p q : Nat × Nat) :
    IntMul (intClassOfCodes.{u} p) (intClassOfCodes.{u} q) (intClassOfCodes.{u} (mulIntCodes p q)) :=
  intMulGraph_natEncode_classes p.1 p.2 q.1 q.2

private theorem mulIntCodes_comm (p q : Nat × Nat) : mulIntCodes p q = mulIntCodes q p := by
  apply Prod.ext <;> simp [mulIntCodes, Nat.mul_comm, Nat.add_comm]

/-- La igualdad de clases equivale a la igualdad de los productos cruzados.
Para la igualdad no se necesita que los denominadores sean positivos. -/
theorem ratClassOfCodes_eq_iff_products (p q : FractionCodes) :
    ratClassOfCodes.{u} p = ratClassOfCodes.{u} q ↔
      intClassOfCodes.{u} (mulIntCodes p.num q.den) =
        intClassOfCodes.{u} (mulIntCodes q.num p.den) := by
  have hl := mulIntCodes_value.{u} p.num q.den
  have hr : IntMul (intClassOfCodes.{u} p.den) (intClassOfCodes.{u} q.num)
      (intClassOfCodes.{u} (mulIntCodes q.num p.den)) := by
    rw [mulIntCodes_comm q.num p.den]
    exact mulIntCodes_value p.den q.num
  refine (TA_PRO_00053_ratClass_pairs_eq_iff (intClass_mem p.num) (den_mem_nonzero p)
    (intClass_mem q.num) (den_mem_nonzero q)).trans ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, he⟩
    exact (IntMul_unique (intClass_mem p.num) (intClass_mem q.den) hl hu).trans
      (he.trans (IntMul_unique (intClass_mem p.den) (intClass_mem q.num) hv hr))
  · intro h
    exact ⟨_, _, hl, hr, h⟩

theorem normalizeDenominator_pos (p : FractionCodes) :
    (normalizeDenominator p).den.2 < (normalizeDenominator p).den.1 := by
  unfold normalizeDenominator
  split
  · assumption
  · exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt ‹¬ p.den.1 < p.den.2›) (Ne.symm p.den_ne)

/-- La corrección de signo no altera la clase aunque los pares hayan cambiado. -/
theorem normalizeDenominator_class (p : FractionCodes) :
    ratClassOfCodes.{u} (normalizeDenominator p) = ratClassOfCodes.{u} p := by
  unfold normalizeDenominator
  split
  · apply (ratClassOfCodes_eq_iff_products _ p).mpr
    congr 1
    apply Prod.ext <;> simp [mulIntCodes, Nat.mul_comm, Nat.add_comm]
  · rfl

private theorem den_pos (p : FractionCodes) (hp : p.den.2 < p.den.1) :
    IntLT intZero (intClassOfCodes.{u} p.den) := by
  refine ⟨?_, ?_⟩
  · exact (TA_PRO_00048_intLE_natEncode_classes_iff 0 0 p.den.1 p.den.2).mpr
      (by simpa only [Nat.zero_add, Nat.add_zero] using Nat.le_of_lt hp)
  · exact fun h => p.den_ne ((intClass_eq_zero_iff p.den).mp h.symm)

private theorem cross_product_strict (p q : FractionCodes)
    (hp : p.den.2 < p.den.1) (hq : q.den.2 < q.den.1) :
    RatLT (ratClassOfCodes.{u} p) (ratClassOfCodes.{u} q) ↔
      IntLT (intClassOfCodes.{u} (mulIntCodes p.num q.den))
        (intClassOfCodes.{u} (mulIntCodes q.num p.den)) := by
  refine TA_COR_00009_ratLT_classes_iff (intClass_mem p.num) (den_mem_nonzero p)
    (intClass_mem q.num) (den_mem_nonzero q) (den_pos p hp) (den_pos q hq)
    (mulIntCodes_value p.num q.den) ?_
  rw [mulIntCodes_comm q.num p.den]
  exact mulIntCodes_value p.den q.num

/-- Cada salida caracteriza la alternativa correspondiente en las clases
conjuntistas de los datos originales, no solo en los pares normalizados. -/
theorem TA_PRO_00172_compare_codes_spec (p q : FractionCodes) (o : Ordering) :
    compareRatCodes p q = o ↔ RatComparisonHolds (ratClassOfCodes.{u} p) (ratClassOfCodes.{u} q) o := by
  rw [← normalizeDenominator_class p, ← normalizeDenominator_class q]
  let p' := normalizeDenominator p
  let q' := normalizeDenominator q
  have h := TA_COR_00006_compare_codes_spec.{u} (mulIntCodes p'.num q'.den)
    (mulIntCodes q'.num p'.den) o
  exact h.trans (by
    cases o
    · exact (cross_product_strict p' q' (normalizeDenominator_pos p)
        (normalizeDenominator_pos q)).symm
    · exact (ratClassOfCodes_eq_iff_products p' q').symm
    · exact (cross_product_strict q' p' (normalizeDenominator_pos q)
        (normalizeDenominator_pos p)).symm)

/-- Cambiar cualquiera de las fracciones, incluso las dos a la vez, no
cambia la salida si se conservan las clases racionales. -/
theorem compareRatCodes_congr {p p' q q' : FractionCodes}
    (hp : ratClassOfCodes.{u} p = ratClassOfCodes.{u} p')
    (hq : ratClassOfCodes.{u} q = ratClassOfCodes.{u} q') :
    compareRatCodes p q = compareRatCodes p' q' := by
  symm
  apply (TA_PRO_00172_compare_codes_spec.{u} p' q' (compareRatCodes p q)).mpr
  rw [← hp, ← hq]
  exact (TA_PRO_00172_compare_codes_spec.{u} p q (compareRatCodes p q)).mp rfl

/-- La invariancia se expresa también mediante la relación que define Q. -/
theorem compareRatCodes_respects_ratRel {p p' q q' : FractionCodes}
    (hp : ratRel (ratPairOfCodes.{u} p) (ratPairOfCodes.{u} p'))
    (hq : ratRel (ratPairOfCodes.{u} q) (ratPairOfCodes.{u} q')) :
    compareRatCodes p q = compareRatCodes p' q' :=
  compareRatCodes_congr.{u} ((TA_PRO_00053_ratClass_eq_iff (ratPair_mem p) (ratPair_mem p')).mpr hp)
    ((TA_PRO_00053_ratClass_eq_iff (ratPair_mem q) (ratPair_mem q')).mpr hq)

/-- Existencia proposicional de códigos, sin definir una extracción ejecutable. -/
theorem exists_fractionCodes_of_mem {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    ∃ p : FractionCodes, q = ratClassOfCodes p := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_ratClass_pair_of_mem hq
  obtain ⟨a₁, a₂, rfl⟩ := exists_natEncode_intClass_of_mem ha
  obtain ⟨b₁, b₂, rfl⟩ := exists_natEncode_intClass_of_mem (mem_intNonzeroTA_iff.mp hb).1
  exact ⟨⟨(a₁, a₂), (b₁, b₂), fun he => (mem_intNonzeroTA_iff.mp hb).2
    ((intClass_eq_zero_iff (b₁, b₂)).mpr he)⟩, rfl⟩

/-- Exactamente una de las tres alternativas se cumple para cualesquiera racionales. -/
theorem TA_PRO_00172_rat_trichotomy {x y : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) :
    ∃! o : Ordering, RatComparisonHolds x y o := by
  obtain ⟨p, rfl⟩ := exists_fractionCodes_of_mem hx
  obtain ⟨q, rfl⟩ := exists_fractionCodes_of_mem hy
  exact ⟨compareRatCodes p q, (TA_PRO_00172_compare_codes_spec p q _).mp rfl,
    fun o ho => ((TA_PRO_00172_compare_codes_spec p q o).mpr ho).symm⟩

end TratadoAnalisis.Rationals.ExecutableTrichotomy
