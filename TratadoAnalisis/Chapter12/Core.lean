import TratadoAnalisis.Abstract.Chapter04Completion
import TratadoAnalisis.Abstract.Chapter04Field
import TratadoAnalisis.Foundations.RelationalFunctions

/-! Cálculo sobre los portadores de §4.1. Los valores únicos se recuperan por
unión de un singleton separado en el codominio, sin elección de testigos. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

open AbstractCompleteness.Chapter04Field

noncomputable section

def uniqueOutput (S : ZFSet.{u}) (P : ZFSet.{u} → Prop) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.sep P S)

theorem output_spec {S : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (h : ∃! x, x ∈ S ∧ P x) : uniqueOutput S P ∈ S ∧ P (uniqueOutput S P) := by
  obtain ⟨x, hx, hu⟩ := h
  have e : ZFSet.sep P S = {x} := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep, ZFSet.mem_singleton]
    exact ⟨hu z, fun he => he.symm ▸ hx⟩
  unfold uniqueOutput
  rw [e, ZFSet.sUnion_singleton]
  exact hx

/-- Paquete de los datos originales de un cuerpo ordenado conjuntista. -/
structure OrderedFieldData where
  S : ZFSet.{u}
  z : ZFSet.{u}
  o : ZFSet.{u}
  plus : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  times : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop
  ord : ZFSet.{u} → ZFSet.{u} → Prop
  laws : IsOrderedFieldFoundational S z o plus times ord

/-- Un elemento es el conjunto original con su prueba de pertenencia. -/
structure El (F : OrderedFieldData.{u}) where
  val : ZFSet.{u}
  mem : val ∈ F.S

variable {F : OrderedFieldData.{u}}

theorem El.ext {x y : El F} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

def out (F : OrderedFieldData.{u}) (P : ZFSet.{u} → Prop) (h : ∃! x, x ∈ F.S ∧ P x) : El F :=
  ⟨uniqueOutput F.S P, (output_spec h).1⟩

instance : Zero (El F) := ⟨⟨F.z, F.laws.1.1.2.1⟩⟩
instance : One (El F) := ⟨⟨F.o, F.laws.1.2.2.1⟩⟩
instance : Add (El F) := ⟨fun x y => out F _ (F.laws.1.1.1 _ x.mem _ y.mem)⟩
instance : Mul (El F) := ⟨fun x y => out F _ (F.laws.1.2.1 _ x.mem _ y.mem)⟩

theorem plus_spec (x y : El F) : F.plus x.val y.val (x + y).val :=
  (output_spec (F.laws.1.1.1 _ x.mem _ y.mem)).2

theorem times_spec (x y : El F) : F.times x.val y.val (x * y).val :=
  (output_spec (F.laws.1.2.1 _ x.mem _ y.mem)).2

theorem plus_eq {x y t : El F} (h : F.plus x.val y.val t.val) : x + y = t :=
  El.ext ((F.laws.1.1.1 _ x.mem _ y.mem).unique ⟨(x + y).mem, plus_spec x y⟩ ⟨t.mem, h⟩)

theorem times_eq {x y t : El F} (h : F.times x.val y.val t.val) : x * y = t :=
  El.ext ((F.laws.1.2.1 _ x.mem _ y.mem).unique ⟨(x * y).mem, times_spec x y⟩ ⟨t.mem, h⟩)

theorem opp_unique (x : El F) : ∃! y, y ∈ F.S ∧ F.plus x.val y F.z := by
  obtain ⟨y, hy, h, _⟩ := F.laws.1.1.2.2.2.2.2 _ x.mem
  exact ⟨y, ⟨hy, h⟩, fun _ k => rel_add_cancel_left_manual _ _ _ F.laws.1.1 _ _ _ _
    x.mem k.1 hy F.laws.1.1.2.1 k.2 h⟩

instance : Neg (El F) := ⟨fun x => out F _ (opp_unique x)⟩
instance : Sub (El F) := ⟨fun x y => x + -y⟩

theorem plus_assoc (x y z : El F) : x + y + z = x + (y + z) :=
  El.ext (F.laws.1.1.2.2.1 _ _ _ _ _ _ _ x.mem y.mem z.mem (plus_spec x y)
    (plus_spec (x + y) z) (plus_spec y z) (plus_spec x (y + z)))

theorem plus_comm (x y : El F) : x + y = y + x :=
  El.ext (F.laws.1.1.2.2.2.1 _ _ _ _ x.mem y.mem (plus_spec x y) (plus_spec y x))

theorem plus_zero (x : El F) : x + 0 = x := plus_eq (F.laws.1.1.2.2.2.2.1 _ x.mem).1
theorem plus_neg (x : El F) : x + -x = 0 := plus_eq (output_spec (opp_unique x)).2

theorem times_assoc (x y z : El F) : x * y * z = x * (y * z) :=
  El.ext (F.laws.1.2.2.2.1 _ _ _ _ _ _ _ x.mem y.mem z.mem (times_spec x y)
    (times_spec (x * y) z) (times_spec y z) (times_spec x (y * z)))

theorem times_comm (x y : El F) : x * y = y * x :=
  El.ext (F.laws.1.2.2.2.2.1 _ _ _ _ x.mem y.mem (times_spec x y) (times_spec y x))

theorem times_one (x : El F) : x * 1 = x := times_eq (F.laws.1.2.2.2.2.2.1 _ x.mem).1
theorem times_zero (x : El F) : x * 0 = 0 := times_eq (field_mul_zero_bilateral F.laws.1 x.mem).1

theorem times_plus (x y z : El F) : x * (y + z) = x * y + x * z :=
  El.ext (F.laws.1.2.2.2.2.2.2.1.1 _ _ _ _ _ _ _ _ x.mem y.mem z.mem
    (plus_spec y z) (times_spec x (y + z)) (times_spec x y) (times_spec x z)
    (plus_spec (x * y) (x * z)))

theorem times_cancel {x y z : El F} (hz : z ≠ 0) (h : x * z = y * z) : x = y :=
  El.ext (rel_mul_right_cancel_nonzero_manual _ _ _ _ _ F.laws.1 _ _ _ _ _
    x.mem y.mem z.mem (x * z).mem (y * z).mem (fun e => hz (El.ext e))
    (times_spec x z) (times_spec y z) (congrArg El.val h))

theorem inv_unique {x : El F} (h : x ≠ 0) : ∃! y, y ∈ F.S ∧ F.times x.val y F.o := by
  obtain ⟨y, hy, hxy, _⟩ := F.laws.1.2.2.2.2.2.2.2.2 _ x.mem (fun e => h (El.ext e))
  refine ⟨y, ⟨hy, hxy⟩, fun t ht => ?_⟩
  exact field_mul_left_cancel_nonzero F.laws.1 x.mem ht.1 hy F.laws.1.2.2.1
    F.laws.1.2.2.1 (fun e => h (El.ext e)) ht.2 hxy rfl

def recip (x : El F) (h : x ≠ 0) := out F _ (inv_unique h)
theorem times_recip {x : El F} (h : x ≠ 0) : x * recip x h = 1 :=
  times_eq (output_spec (inv_unique h)).2

instance : PartialOrder (El F) where
  le x y := F.ord x.val y.val
  lt x y := StrictFromLeManual F.ord x.val y.val
  le_refl x := F.laws.2.1.1 _ x.mem
  le_trans x y z := F.laws.2.1.2.2.1 _ _ _ x.mem y.mem z.mem
  le_antisymm x y a b := El.ext (F.laws.2.1.2.1 _ _ x.mem y.mem a b)
  lt_iff_le_not_ge x y := by
    change F.ord x.val y.val ∧ x.val ≠ y.val ↔ F.ord x.val y.val ∧ ¬ F.ord y.val x.val
    exact ⟨fun h => ⟨h.1, fun k => h.2 (F.laws.2.1.2.1 _ _ x.mem y.mem h.1 k)⟩,
      fun h => ⟨h.1, fun e => h.2 (e ▸ F.laws.2.1.1 _ x.mem)⟩⟩

theorem comparable (x y : El F) : x ≤ y ∨ y ≤ x :=
  F.laws.2.1.2.2.2 _ _ x.mem y.mem

theorem pos_one (F : OrderedFieldData.{u}) : (0 : El F) < 1 :=
  ordered_zero_lt_one_manual _ _ _ _ _ _ F.laws

theorem translate (x y z : El F) : x + z ≤ y + z ↔ x ≤ y :=
  ⟨rel_add_reflect_le_manual _ _ _ _ _ _ _ _ _ _ _ F.laws x.mem y.mem z.mem
    (x + z).mem (y + z).mem (plus_spec x z) (plus_spec y z),
   fun h => F.laws.2.2.1 _ _ _ _ _ x.mem y.mem z.mem h (plus_spec x z) (plus_spec y z)⟩

theorem translate_lt (x y z : El F) : x + z < y + z ↔ x < y :=
  (add_right_strict_iff F.laws x.mem y.mem z.mem (x + z).mem (y + z).mem
    (plus_spec x z) (plus_spec y z)).symm

theorem scale_lt (x y : El F) {z : El F} (hz : 0 < z) : x * z < y * z ↔ x < y :=
  (mul_right_strict_iff_of_positive F.laws x.mem y.mem z.mem (x * z).mem (y * z).mem
    hz (times_spec x z) (times_spec y z)).symm

theorem scale (x y : El F) {z : El F} (hz : 0 < z) : x * z ≤ y * z ↔ x ≤ y := by
  constructor
  · intro h
    rcases comparable x y with a | a
    · exact a
    exact le_of_eq (times_cancel (ne_of_gt hz)
      (le_antisymm h (rel_mul_right_mono_nonnegative_manual _ _ _ _ _ _ F.laws _ _ _ _ _
        y.mem x.mem z.mem (y * z).mem (x * z).mem a (le_of_lt hz) (times_spec y z) (times_spec x z))))
  · intro h
    exact rel_mul_right_mono_nonnegative_manual _ _ _ _ _ _ F.laws _ _ _ _ _
      x.mem y.mem z.mem (x * z).mem (y * z).mem h (le_of_lt hz) (times_spec x z) (times_spec y z)

end

end TratadoAnalisis.Chapter12
