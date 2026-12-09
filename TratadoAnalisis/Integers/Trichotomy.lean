import TratadoAnalisis.Naturals.OrderedArithmetic

/-!
# Tricotomía ejecutable de los enteros

TA-COR-00006 (Corolario 2.9.6), TA-PRF-00090.
El algoritmo recibe dos pares finitos de naturales. Su corrección se
refiere a las clases conjuntistas de los pares y no requiere una función
que extraiga representantes de un ZFSet.
-/

namespace TratadoAnalisis.Integers.Trichotomy

universe u

open TratadoAnalisis.AbstractCompleteness.Manual0008 (StrictFromLeManual)
open TratadoAnalisis.Naturals.ArithmeticBridge (natEncode)
open TratadoAnalisis.Naturals.OrderedArithmetic (compareNatCodes compareNatCodes_spec)
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Algebra (exists_natEncode_intClass_of_mem)
open TratadoAnalisis.Integers.Order

/-- La clase entera del par de códigos, sin normalizar el representante. -/
def intClassOfCodes (p : Nat × Nat) : ZFSet.{u} :=
  intClass (ZFSet.pair (natEncode p.1) (natEncode p.2))

/-- Compara las sumas cruzadas con el comparador natural ya verificado. -/
def compareIntCodes (p q : Nat × Nat) : Ordering :=
  compareNatCodes (p.1 + q.2) (q.1 + p.2)

/-- Las tres alternativas editoriales sobre las clases de enteros. -/
def IntComparisonHolds (x y : ZFSet.{u}) : Ordering → Prop
  | .lt => StrictFromLeManual IntLE x y
  | .eq => x = y
  | .gt => StrictFromLeManual IntLE y x

private theorem intClassOfCodes_eq_iff (p q : Nat × Nat) :
    intClassOfCodes.{u} p = intClassOfCodes.{u} q ↔ p.1 + q.2 = q.1 + p.2 := by
  simpa only [intClassOfCodes, Nat.add_comm p.2 q.1] using
    (TA_PRO_00038_natEncode_class_eq_iff p.1 p.2 q.1 q.2 :
      intClassOfCodes.{u} p = intClassOfCodes.{u} q ↔ p.1 + q.2 = p.2 + q.1)

private theorem intClassOfCodes_strict_iff (p q : Nat × Nat) :
    StrictFromLeManual IntLE (intClassOfCodes.{u} p) (intClassOfCodes.{u} q) ↔
      p.1 + q.2 < q.1 + p.2 := by
  change (IntLE (intClassOfCodes.{u} p) (intClassOfCodes.{u} q) ∧
    intClassOfCodes.{u} p ≠ intClassOfCodes.{u} q) ↔ _
  have hle : IntLE (intClassOfCodes.{u} p) (intClassOfCodes.{u} q) ↔
      p.1 + q.2 ≤ q.1 + p.2 := TA_PRO_00048_intLE_natEncode_classes_iff p.1 p.2 q.1 q.2
  have heq := intClassOfCodes_eq_iff.{u} p q
  exact ⟨fun ⟨h, hn⟩ => Nat.lt_of_le_of_ne (hle.mp h) (fun e => hn (heq.mpr e)),
    fun h => ⟨hle.mpr (Nat.le_of_lt h), fun e => (Nat.ne_of_lt h) (heq.mp e)⟩⟩

/-- Cada salida del algoritmo caracteriza exactamente la alternativa
correspondiente para el orden conjuntista. -/
theorem TA_COR_00006_compare_codes_spec (p q : Nat × Nat) (o : Ordering) :
    compareIntCodes p q = o ↔ IntComparisonHolds (intClassOfCodes.{u} p) (intClassOfCodes.{u} q) o := by
  have h := compareNatCodes_spec (p.1 + q.2) (q.1 + p.2)
  cases o
  · exact h.1.trans (intClassOfCodes_strict_iff p q).symm
  · exact h.2.1.trans (intClassOfCodes_eq_iff p q).symm
  · exact h.2.2.trans (intClassOfCodes_strict_iff q p).symm

/-- Se pueden cambiar ambos representantes a la vez. No se exige que
los pares coincidan, sino que representen las mismas clases. -/
theorem compareIntCodes_congr {p p' q q' : Nat × Nat}
    (hp : intClassOfCodes.{u} p = intClassOfCodes.{u} p')
    (hq : intClassOfCodes.{u} q = intClassOfCodes.{u} q') :
    compareIntCodes p q = compareIntCodes p' q' := by
  symm
  apply (TA_COR_00006_compare_codes_spec.{u} p' q' (compareIntCodes p q)).mpr
  rw [← hp, ← hq]
  exact (TA_COR_00006_compare_codes_spec.{u} p q (compareIntCodes p q)).mp rfl

/-- La independencia de representantes también se expresa directamente
con la relación de equivalencia que define el cociente entero. -/
theorem compareIntCodes_respects_intRel {p p' q q' : Nat × Nat}
    (hp : intRel (ZFSet.pair (natEncode p.1 : ZFSet.{u}) (natEncode p.2))
      (ZFSet.pair (natEncode p'.1) (natEncode p'.2)))
    (hq : intRel (ZFSet.pair (natEncode q.1 : ZFSet.{u}) (natEncode q.2))
      (ZFSet.pair (natEncode q'.1) (natEncode q'.2))) :
    compareIntCodes p q = compareIntCodes p' q' :=
  compareIntCodes_congr.{u}
    ((TA_PRO_00038_natEncode_class_eq_iff p.1 p.2 p'.1 p'.2).mpr
      ((intRel_natEncode_iff p.1 p.2 p'.1 p'.2).mp hp))
    ((TA_PRO_00038_natEncode_class_eq_iff q.1 q.2 q'.1 q'.2).mpr
      ((intRel_natEncode_iff q.1 q.2 q'.1 q'.2).mp hq))

/-- Para dos enteros cualesquiera se cumple exactamente una alternativa.
Los representantes se usan solo dentro de la demostración proposicional. -/
theorem TA_COR_00006_int_trichotomy {x y : ZFSet.{u}}
    (hx : x ∈ integersTA) (hy : y ∈ integersTA) :
    ∃! o : Ordering, IntComparisonHolds x y o := by
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  obtain ⟨c, d, rfl⟩ := exists_natEncode_intClass_of_mem hy
  let p := (a, b)
  let q := (c, d)
  refine ⟨compareIntCodes p q, (TA_COR_00006_compare_codes_spec.{u} p q _).mp rfl, ?_⟩
  intro o ho
  exact ((TA_COR_00006_compare_codes_spec.{u} p q o).mpr ho).symm

end TratadoAnalisis.Integers.Trichotomy
