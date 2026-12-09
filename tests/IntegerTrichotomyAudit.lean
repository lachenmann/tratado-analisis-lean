import TratadoAnalisis.Integers.Trichotomy
import TratadoAnalisis.Rationals.OrderPrep

open TratadoAnalisis.Integers.Trichotomy
open TratadoAnalisis.Integers.Construction (intRel_natEncode_iff integersTA)
open TratadoAnalisis.Rationals.OrderPrep (IntLT)

universe u

/- Verificación de las tres alternativas sobre el orden usado por Q. -/
example (p q : Nat × Nat) :
    (compareIntCodes p q = .lt ↔ IntLT (intClassOfCodes.{u} p) (intClassOfCodes.{u} q)) ∧
    (compareIntCodes p q = .eq ↔ intClassOfCodes.{u} p = intClassOfCodes.{u} q) ∧
    (compareIntCodes p q = .gt ↔ IntLT (intClassOfCodes.{u} q) (intClassOfCodes.{u} p)) :=
  ⟨TA_COR_00006_compare_codes_spec p q .lt, TA_COR_00006_compare_codes_spec p q .eq,
    TA_COR_00006_compare_codes_spec p q .gt⟩

example {x y : ZFSet.{u}} (hx : x ∈ integersTA) (hy : y ∈ integersTA) :
    ∃! o : Ordering, match o with
      | .lt => IntLT x y
      | .eq => x = y
      | .gt => IntLT y x :=
  TA_COR_00006_int_trichotomy hx hy

/- Reducción de Lean, sin un decisor clásico para el portador. -/
example : compareIntCodes (0, 5) (1, 3) = .lt := rfl
example : compareIntCodes (0, 5) (3, 8) = .eq := rfl
example : compareIntCodes (5, 1) (2, 9) = .gt := rfl

/- El teorema de invariancia admite cambiar ambos pares (−5 y −2). -/
example : compareIntCodes (0, 5) (1, 3) = compareIntCodes (3, 8) (7, 9) :=
  compareIntCodes_respects_intRel.{0}
    ((intRel_natEncode_iff 0 5 3 8).mpr rfl)
    ((intRel_natEncode_iff 1 3 7 9).mpr rfl)

#print axioms intClassOfCodes
#print axioms compareIntCodes
#print axioms IntComparisonHolds
#print axioms TA_COR_00006_compare_codes_spec
#print axioms compareIntCodes_congr
#print axioms compareIntCodes_respects_intRel
#print axioms TA_COR_00006_int_trichotomy
