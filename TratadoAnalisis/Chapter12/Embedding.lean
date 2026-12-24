import TratadoAnalisis.Chapter12.Fractions

/-! Los puntos llevan una prueba de pertenencia. La ley de cada aplicación
se transporta de vuelta al triple de §4.8.1 y a las relaciones originales. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.IntegerPrep Rationals.Construction Rationals.Additive Rationals.Multiplicative
open Rationals.Algebra Rationals.OrderDefinition Rationals.Field

open Naturals.Recursion Foundations.FunctionInverse Foundations.FunctionImage
noncomputable section

def QF : OrderedFieldData.{u} := ⟨rationalsTA, ratZero, ratOne, RatAdd, RatMul, RatLE,
  Dedekind.EmbeddingField.rationals_orderedField⟩
abbrev Q := El QF

abbrev Emb (E F : OrderedFieldData.{u}) (g : ZFSet.{u}) :=
  IsOrderedFieldEmbeddingTriple E.S F.S E.z E.o F.z F.o E.plus E.times F.plus F.times E.ord F.ord g

abbrev Completion (F : OrderedFieldData.{u}) (g : ZFSet.{u}) :=
  IsRationalOrderedCompletion F.S F.z F.o F.plus F.times F.ord g

abbrev Complete (F : OrderedFieldData.{u}) :=
  IsCompleteOrderedFieldFoundational F.S F.z F.o F.plus F.times F.ord

abbrev Arch (F : OrderedFieldData.{u}) := IsArchimedeanGraphEditorialManual F.S F.z F.o F.plus F.ord

variable {E F : OrderedFieldData.{u}} {g : ZFSet.{u}}

theorem realize_embedding (f : El E → El F) (hg : IsFunctionTriple E.S F.S g)
    (hv : ∀ x, FunctionValue E.S F.S g x.val (f x).val)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ha : ∀ x y, f (x + y) = f x + f y) (hm : ∀ x y, f (x * y) = f x * f y)
    (hl : ∀ x y, x ≤ y ↔ f x ≤ f y) : Emb E F g := by
  have val {x y} (h : FunctionValue E.S F.S g x y) : y = (f ⟨x, value_domain hg h⟩).val :=
    functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hg) (value_domain hg h) h (hv _)
  refine ⟨E.laws, F.laws, ⟨hg, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b v h k
    let x : El E := ⟨a, value_domain hg h⟩
    let y : El E := ⟨b, value_domain hg k⟩
    have eq : f x = f y := El.ext ((val h).symm.trans (val k))
    exact congrArg El.val (le_antisymm ((hl x y).mpr (le_of_eq eq))
      ((hl y x).mpr (le_of_eq eq.symm)))
  · have h := hv 0
    rw [h0] at h
    exact h
  · have h := hv 1
    rw [h1] at h
    exact h
  · intro a b c x y z h k l op
    rw [val h, val k, val l, ← plus_eq (F := E) (x := ⟨a, value_domain hg h⟩)
      (y := ⟨b, value_domain hg k⟩) (t := ⟨c, value_domain hg l⟩) op, ha]
    exact plus_spec _ _
  · intro a b c x y z h k l op
    rw [val h, val k, val l, ← times_eq (F := E) (x := ⟨a, value_domain hg h⟩)
      (y := ⟨b, value_domain hg k⟩) (t := ⟨c, value_domain hg l⟩) op, hm]
    exact times_spec _ _
  · intro a b x y h k
    rw [val h, val k]
    exact hl ⟨a, value_domain hg h⟩ ⟨b, value_domain hg k⟩

theorem reflect_inj {f : El E → El F} (hl : ∀ x y, x ≤ y ↔ f x ≤ f y)
    {x y} (e : f x = f y) : x = y :=
  le_antisymm ((hl x y).mpr (le_of_eq e)) ((hl y x).mpr (le_of_eq e.symm))

theorem reflect_lt {f : El E → El F} (hl : ∀ x y, x ≤ y ↔ f x ≤ f y) (x y : El E) :
    x < y ↔ f x < f y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, ← hl, ← hl]

theorem map_recip {f : El E → El F} (h1 : f 1 = 1) (hm : ∀ x y, f (x * y) = f x * f y)
    {x : El E} (hx : x ≠ 0) (hf : f x ≠ 0) : f (recip x hx) = recip (f x) hf := by
  apply times_cancel hf
  rw [times_comm, ← hm, times_recip, h1, times_comm, times_recip]

variable (F)

def j (q : Q.{u}) : El F := rational F q.mem

theorem j_value (q : Q.{u}) :
    FunctionValue rationalsTA F.S (rationalCopy F) q.val (j F q).val := rational_spec F q.mem

theorem j_zero : j F 0 = 0 := rational_zero F
theorem j_one : j F 1 = 1 := rational_one F

theorem j_add (x y : Q.{u}) : j F (x + y) = j F x + j F y :=
  rational_add F x.mem y.mem (x + y).mem (plus_spec x y)

theorem j_mul (x y : Q.{u}) : j F (x * y) = j F x * j F y :=
  rational_mul F x.mem y.mem (x * y).mem (times_spec x y)

theorem j_le (x y : Q.{u}) : x ≤ y ↔ j F x ≤ j F y := rational_le F x.mem y.mem
theorem j_lt (x y : Q.{u}) : x < y ↔ j F x < j F y := reflect_lt (j_le F) x y

theorem j_neg (x : Q.{u}) : j F (-x) = -(j F x) := by
  apply neg_eq
  rw [plus_comm, ← j_add, plus_neg, j_zero]

theorem j_nonzero {x : Q.{u}} (h : x ≠ 0) : j F x ≠ 0 :=
  fun e => h (reflect_inj (j_le F) (e.trans (j_zero F).symm))

theorem j_recip {x : Q.{u}} (h : x ≠ 0) :
    j F (recip x h) = recip (j F x) (j_nonzero F h) :=
  map_recip (j_one F) (j_mul F) h (j_nonzero F h)

theorem rational_neg {x y : ZFSet.{u}} (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hn : RatNeg x y) : rational F hy = -rational F hx := by
  obtain ⟨t, ht, h⟩ := ratAdd_exists hx hy
  obtain rfl := ratAdd_neg_right hx hn h
  apply neg_eq
  rw [plus_comm, ← rational_add F hx hy ht h]
  exact rational_zero F

theorem rational_nonzero {x : ZFSet.{u}} (hx : x ∈ ratNonzeroTA) :
    rational F (mem_ratNonzeroTA_iff.mp hx).1 ≠ 0 :=
  j_nonzero F (x := ⟨x, (mem_ratNonzeroTA_iff.mp hx).1⟩)
    (fun e => (mem_ratNonzeroTA_iff.mp hx).2 (congrArg El.val e))

theorem rational_inv {x y : ZFSet.{u}} (hx : x ∈ ratNonzeroTA) (hy : y ∈ rationalsTA)
    (hi : RatInv x y) :
    rational F hy = recip (rational F (mem_ratNonzeroTA_iff.mp hx).1) (rational_nonzero F hx) := by
  apply times_cancel (rational_nonzero F hx)
  rw [times_comm, ← rational_mul F _ hy ratOne_mem_rationalsTA (TA_PRO_00063_inverse_law hx hi).1,
    rational_one, times_comm, times_recip]

theorem rational_embedding : Emb QF F (rationalCopy F) :=
  realize_embedding (j F) (rational_isFunction F) (j_value F) (j_zero F)
    (j_one F) (j_add F) (j_mul F) (j_le F)

def rationalImage := functionImage rationalsTA F.S (rationalCopy F) rationalsTA

theorem rational_subfield :
    IsSubfieldRelationalManual F.S (rationalImage F) F.z F.o F.plus F.times :=
  orderedFieldEmbedding_image_isSubfield (rational_embedding F)

theorem fraction_prime (t : Fraction.{u}) : (fraction F t).val ∈ prime F := by
  obtain ⟨_, sub, _, _, _, mul, _, inv⟩ := prime_field F
  have hn := denominator_ne F t.hb
  obtain ⟨i, hi, hm, _⟩ := inv _ (integer_prime F t.den) (fun e => hn (El.ext e))
  have ei := (inv_unique hn).unique ⟨sub hi, hm⟩
    ⟨(recip _ hn).mem, (output_spec (inv_unique hn)).2⟩
  obtain ⟨v, hv, hs⟩ := mul _ _ (integer_prime F t.ha) hi
  have e : (fraction F t).val = v :=
    (F.laws.1.2.1 _ (integer F t.ha).mem _ (recip _ hn).mem).unique
      ⟨(fraction F t).mem, times_spec (integer F t.ha) (recip _ hn)⟩ ⟨sub hv, ei ▸ hs⟩
  exact e.symm ▸ hv

theorem rational_image_eq_prime : rationalImage F = prime F := by
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨_, a, _, hv⟩ := mem_functionImage_iff.mp h
    obtain ⟨_, _, t, _, rfl⟩ := functionOfRelation_value_iff.mp hv
    exact fraction_prime F t
  · exact fun h => primeSubfieldCore_subset_subfield_manual _ _ _ _ _ _ (rational_subfield F) h

end

end TratadoAnalisis.Chapter12
