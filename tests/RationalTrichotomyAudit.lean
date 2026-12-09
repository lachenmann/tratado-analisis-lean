import TratadoAnalisis.Rationals.ExecutableTrichotomy

open TratadoAnalisis.Integers.Construction (TA_PRO_00038_natEncode_class_eq_iff)
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Rationals.Construction (rationalsTA)
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.TotalOrder (RatLT)

universe u

example (p q : FractionCodes) :
    (compareRatCodes p q = .lt ↔ RatLT (ratClassOfCodes.{u} p) (ratClassOfCodes.{u} q)) ∧
    (compareRatCodes p q = .eq ↔ ratClassOfCodes.{u} p = ratClassOfCodes.{u} q) ∧
    (compareRatCodes p q = .gt ↔ RatLT (ratClassOfCodes.{u} q) (ratClassOfCodes.{u} p)) :=
  ⟨TA_PRO_00172_compare_codes_spec p q .lt, TA_PRO_00172_compare_codes_spec p q .eq,
    TA_PRO_00172_compare_codes_spec p q .gt⟩

example {x y : ZFSet.{u}} (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) :
    ∃! o : Ordering, match o with
      | .lt => RatLT x y
      | .eq => x = y
      | .gt => RatLT y x :=
  TA_PRO_00172_rat_trichotomy hx hy

private def p : FractionCodes := ⟨(0, 2), (3, 0), by decide⟩   -- −2/3
private def p' : FractionCodes := ⟨(5, 1), (1, 7), by decide⟩ -- 4/(−6)
private def q : FractionCodes := ⟨(1, 0), (4, 0), by decide⟩   -- 1/4
private def q' : FractionCodes := ⟨(2, 5), (3, 15), by decide⟩ -- (−3)/(−12)

/- Las tres salidas se reducen, también con denominadores negativos. -/
example : compareRatCodes p q = .lt := rfl
example : compareRatCodes p p' = .eq := rfl
example : compareRatCodes q' p' = .gt := rfl
example : compareRatCodes p' q' = .lt := rfl

private theorem intCodeClass_eq {m n : Nat × Nat} (h : m.1 + n.2 = m.2 + n.1) :
    intClassOfCodes.{0} m = intClassOfCodes.{0} n :=
  (TA_PRO_00038_natEncode_class_eq_iff m.1 m.2 n.1 n.2).mpr h

/- Usamos la invariancia general, cambiando signo y escala de ambos pares. -/
example : compareRatCodes p q = compareRatCodes p' q' :=
  compareRatCodes_congr.{0}
    ((ratClassOfCodes_eq_iff_products p p').mpr (intCodeClass_eq rfl))
    ((ratClassOfCodes_eq_iff_products q q').mpr (intCodeClass_eq rfl))

#print axioms FractionCodes
#print axioms mulIntCodes
#print axioms normalizeDenominator
#print axioms compareRatCodes
#print axioms ratPairOfCodes
#print axioms ratClassOfCodes
#print axioms RatComparisonHolds
#print axioms ratClassOfCodes_mem
#print axioms ratClassOfCodes_eq_iff_products
#print axioms normalizeDenominator_pos
#print axioms normalizeDenominator_class
#print axioms TA_PRO_00172_compare_codes_spec
#print axioms compareRatCodes_congr
#print axioms compareRatCodes_respects_ratRel
#print axioms exists_fractionCodes_of_mem
#print axioms TA_PRO_00172_rat_trichotomy
