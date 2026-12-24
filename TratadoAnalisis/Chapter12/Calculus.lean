import TratadoAnalisis.Chapter12.Core

/-! Identidades para el cálculo con diferencias y fracciones, y descenso
de evaluaciones invariantes a triples conjuntistas. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

noncomputable section
variable {F : OrderedFieldData.{u}}

theorem plus_cancel {x y z : El F} (e : x + z = y + z) : x = y :=
  le_antisymm ((translate x y z).mp (le_of_eq e)) ((translate y x z).mp (le_of_eq e.symm))

theorem neg_eq {x y : El F} (h : y + x = 0) : y = -x :=
  plus_cancel (h.trans ((plus_comm (-x) x).trans (plus_neg x)).symm)

theorem neg_neg_el (x : El F) : - -x = x := (neg_eq (plus_neg x)).symm

theorem minus_plus (x y : El F) : x - y + y = x := by
  change x + -y + y = x
  rw [plus_assoc, plus_comm (-y), plus_neg, plus_zero]

theorem minus_zero (x : El F) : x - 0 = x := by
  rw [← plus_zero (x - 0), minus_plus]

theorem plus_swap (x y z : El F) : x + y + z = x + z + y := by
  rw [plus_assoc, plus_comm y, ← plus_assoc]

theorem plus_four (a b c d : El F) : a + b + (c + d) = a + c + (b + d) := by
  rw [← plus_assoc, plus_swap a b c, plus_assoc]

theorem times_swap (x y z : El F) : x * y * z = x * z * y := by
  rw [times_assoc, times_comm y, ← times_assoc]

theorem times_four (a b c d : El F) : a * b * (c * d) = a * c * (b * d) := by
  rw [← times_assoc, times_swap a b c, times_assoc]

theorem minus_le (a b c d : El F) : a - b ≤ c - d ↔ a + d ≤ c + b := by
  rw [← translate (a - b) (c - d) (b + d), ← plus_assoc, minus_plus,
    plus_comm b d, ← plus_assoc, minus_plus]

theorem minus_sum (a b c d : El F) : a - b + (c - d) = (a + c) - (b + d) := by
  apply plus_cancel (z := b + d)
  rw [minus_plus, plus_four, minus_plus, minus_plus]

theorem plus_times (x y z : El F) : (x + y) * z = x * z + y * z := by
  rw [times_comm, times_plus, times_comm z, times_comm z]

theorem times_minus (x y z : El F) : x * (y - z) = x * y - x * z := by
  apply plus_cancel (z := x * z)
  rw [minus_plus, ← times_plus, minus_plus]

theorem times_neg (x y : El F) : x * -y = -(x * y) := by
  apply neg_eq
  rw [plus_comm, ← times_plus, plus_neg, times_zero]

theorem neg_times (x y : El F) : -x * y = -(x * y) := by
  rw [times_comm, times_neg, times_comm]

theorem minus_mul (a b c d : El F) : (a - b) * (c - d) = (a * c + b * d) - (a * d + b * c) := by
  rw [times_minus, times_comm (a - b) c, times_comm (a - b) d, times_minus, times_minus,
    times_comm c a, times_comm c b, times_comm d a, times_comm d b]
  have e : -(a * d - b * d) = b * d - a * d := by
    symm
    apply neg_eq
    rw [minus_sum, plus_comm (a * d), show ∀ z : El F, z - z = 0 from plus_neg]
  change a * c - b * c + -(a * d - b * d) = _
  rw [e, minus_sum, plus_comm (b * c)]

theorem div_cancel (x : El F) {y : El F} (hy : y ≠ 0) : x * recip y hy * y = x := by
  rw [times_swap, times_assoc, times_recip, times_one]

variable {A B : ZFSet.{u}} {g : ZFSet.{u}}

def readValue (h : IsFunctionTriple A F.S g) {x : ZFSet.{u}} (hx : x ∈ A) : El F :=
  out F _ (functionValue_exists_unique (TA_PRO_00014_mem_functionSpace_iff.mpr h) hx)

theorem read_spec (h : IsFunctionTriple A F.S g) {x : ZFSet.{u}} (hx : x ∈ A) :
    FunctionValue A F.S g x (readValue (F := F) h hx).val :=
  (output_spec (functionValue_exists_unique (TA_PRO_00014_mem_functionSpace_iff.mpr h) hx)).2

theorem read_eq (h : IsFunctionTriple A F.S g) {x : ZFSet.{u}} (hx : x ∈ A)
    {y : El F} (hy : FunctionValue A F.S g x y.val) : readValue (F := F) h hx = y :=
  El.ext (functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr h) hx
    (read_spec (F := F) h hx) hy)

theorem value_domain (h : IsFunctionTriple A B g) {x y : ZFSet.{u}}
    (v : FunctionValue A B g x y) : x ∈ A := by
  obtain ⟨G, e, hG⟩ := h
  obtain ⟨a, ha, b, _, eq⟩ := hG.1 _ ((functionValue_iff_graph e).mp v)
  exact (ZFSet.pair_injective eq).1.symm ▸ ha

/-- El grafo se separa en A × F. X sólo indexa los testigos locales. -/
def descend {X : Type*} (A : ZFSet.{u}) (p : X → ZFSet.{u}) (f : X → El F) :=
  functionOfRelation A F.S (fun x y => ∃ t, x = p t ∧ y = (f t).val)

theorem descend_value {X : Type*} {p : X → ZFSet.{u}} {f : X → El F}
    (t : X) (ht : p t ∈ A) : FunctionValue A F.S (descend A p f) (p t) (f t).val :=
  functionOfRelation_value_iff.mpr ⟨ht, (f t).mem, t, rfl, rfl⟩

theorem descend_isFunction {X : Type*} {p : X → ZFSet.{u}} {f : X → El F}
    (cover : ∀ x ∈ A, ∃ t, x = p t)
    (congruent : ∀ a b, p a = p b → f a = f b) :
    IsFunctionTriple A F.S (descend A p f) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro x hx
  obtain ⟨t, rfl⟩ := cover x hx
  refine ⟨(f t).val, ⟨(f t).mem, t, rfl, rfl⟩, ?_⟩
  rintro y ⟨_, s, e, rfl⟩
  exact congrArg El.val (congruent t s e).symm

theorem descend_unique {X : Type*} {p : X → ZFSet.{u}} {f : X → El F}
    (hd : IsFunctionTriple A F.S (descend A p f)) (hg : IsFunctionTriple A F.S g)
    (hv : ∀ t, FunctionValue A F.S g (p t) (f t).val) : g = descend A p f := by
  have hm := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  apply (function_eq_iff_values hm (TA_PRO_00014_mem_functionSpace_iff.mpr hd)).mpr
  intro x hx y z hy hz
  obtain ⟨_, _, t, rfl, rfl⟩ := functionOfRelation_value_iff.mp hz
  exact functionValue_unique hm hx hy (hv t)

/-- Dos funciones con un valor común dan la misma respuesta a cualquier
consulta de evaluación en esos argumentos. -/
theorem common_value {A' f x x' b y : ZFSet.{u}} (hf : IsFunctionTriple A B f)
    (hg : IsFunctionTriple A' B g) (a : FunctionValue A B f x b)
    (a' : FunctionValue A' B g x' b) :
    FunctionValue A B f x y ↔ FunctionValue A' B g x' y := by
  constructor
  · intro h
    have e := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hf)
      (value_domain hf a) a h
    exact e ▸ a'
  · intro h
    have e := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hg)
      (value_domain hg a') a' h
    exact e ▸ a

end

end TratadoAnalisis.Chapter12
