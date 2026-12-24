import TratadoAnalisis.Chapter12.Integers
import TratadoAnalisis.Dedekind.EmbeddingField
import TratadoAnalisis.Rationals.PositiveDenominator

/-! §§12.2.1–5. Evaluación de todos los pares, incluidos los de denominador
negativo. La normalización del signo sólo interviene al comparar clases. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Integers.Construction Integers.Operations Integers.Multiplication Integers.Algebra
open Integers.Order AbstractCompleteness.NumeralArithmetic
open Foundations.FunctionInverse Foundations.FunctionImage
open Rationals.IntegerPrep Rationals.Construction Rationals.Additive Rationals.Multiplicative
open Rationals.Algebra Rationals.OrderDefinition Rationals.Field

open Integers.Domain Rationals.OrderWellDefined Rationals.PositiveDenominator

noncomputable section

structure Fraction where
  a : ZFSet.{u}
  b : ZFSet.{u}
  ha : a ∈ integersTA
  hb : b ∈ intNonzeroTA

def Fraction.pair (t : Fraction.{u}) := ZFSet.pair t.a t.b

theorem Fraction.domain (t : Fraction.{u}) : t.pair ∈ ratDomain :=
  mem_ratDomain_iff.mpr ⟨t.a, t.b, t.ha, t.hb, rfl⟩

theorem Fraction.den (t : Fraction.{u}) : t.b ∈ integersTA := (mem_intNonzeroTA_iff.mp t.hb).1

variable (F : OrderedFieldData.{u})

theorem denominator_ne {b : ZFSet.{u}} (hb : b ∈ intNonzeroTA) :
    integer F (mem_intNonzeroTA_iff.mp hb).1 ≠ 0 := by
  intro e
  exact (mem_intNonzeroTA_iff.mp hb).2 (integer_inj F _ intZero_mem_integersTA
    (e.trans (integer_zero F).symm))

def fraction (t : Fraction.{u}) :=
  integer F t.ha * recip (integer F t.den) (denominator_ne F t.hb)

theorem fraction_clear (t : Fraction.{u}) :
    fraction F t * integer F t.den = integer F t.ha :=
  div_cancel _ (denominator_ne F t.hb)

def psi := descend ratDomain Fraction.pair (fraction F)

theorem psi_isFunction : IsFunctionTriple ratDomain F.S (psi F) := by
  apply descend_isFunction
  · intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_ratDomain_iff.mp hp
    exact ⟨⟨a, b, ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩ e
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
    rfl

theorem psi_value (t : Fraction.{u}) :
    FunctionValue ratDomain F.S (psi F) t.pair (fraction F t).val :=
  descend_value (p := Fraction.pair) (f := fraction F) t t.domain

theorem fraction_congr (s t : Fraction.{u}) (e : ratClass s.pair = ratClass t.pair) :
    fraction F s = fraction F t := by
  obtain ⟨p, _, hp, hq, rfl⟩ := (TA_PRO_00053_ratClass_pairs_eq_iff s.ha s.hb t.ha t.hb).mp e
  have hpm : p ∈ integersTA := funcFoundational_value_mem intMulGraph_isFunc hp
  apply times_cancel (denominator_ne F t.hb)
  apply times_cancel (denominator_ne F s.hb)
  rw [times_swap (fraction F s), fraction_clear, fraction_clear, times_comm (integer F t.ha)]
  exact (integer_mul F s.ha t.den hpm hp).symm.trans (integer_mul F s.den t.ha hpm hq)

theorem psi_invariant (s t : Fraction.{u}) (h : ratRel s.pair t.pair) :
    fraction F s = fraction F t :=
  fraction_congr F s t ((TA_PRO_00053_ratClass_eq_iff s.domain t.domain).mpr h)

def rationalCopy := descend rationalsTA (fun t => ratClass t.pair) (fraction F)

theorem rational_isFunction : IsFunctionTriple rationalsTA F.S (rationalCopy F) := by
  refine descend_isFunction ?_ (fraction_congr F)
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_ratClass_pair_of_mem hx
  exact ⟨⟨a, b, ha, hb⟩, rfl⟩

/-- §12.2.3. La ecuación de descenso vale en todo el dominio de fracciones. -/
theorem rational_factor {p y : ZFSet.{u}} (hp : p ∈ ratDomain) :
    FunctionValue ratDomain F.S (psi F) p y ↔
      FunctionValue rationalsTA F.S (rationalCopy F) (ratClass p) y := by
  have hc := ratClass_mem_rationalsTA hp
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_ratDomain_iff.mp hp
  let t : Fraction := ⟨a, b, ha, hb⟩
  exact common_value (psi_isFunction F) (rational_isFunction F) (psi_value F t)
    (descend_value (p := fun t : Fraction => ratClass t.pair) (f := fraction F) t hc)

theorem psi_respects {p q y : ZFSet.{u}} (hp : p ∈ ratDomain) (hq : q ∈ ratDomain)
    (h : ratRel p q) :
    FunctionValue ratDomain F.S (psi F) p y ↔ FunctionValue ratDomain F.S (psi F) q y := by
  rw [rational_factor F hp, rational_factor F hq, (TA_PRO_00053_ratClass_eq_iff hp hq).mpr h]

theorem rational_unique {g : ZFSet.{u}} (hg : IsFunctionTriple rationalsTA F.S g)
    (h : ∀ t : Fraction.{u}, FunctionValue rationalsTA F.S g (ratClass t.pair)
      (fraction F t).val) : g = rationalCopy F :=
  descend_unique (rational_isFunction F) hg h

variable {x y z a b : ZFSet.{u}}

def rational (hx : x ∈ rationalsTA) : El F := readValue (rational_isFunction F) hx

theorem rational_spec (hx : x ∈ rationalsTA) :
    FunctionValue rationalsTA F.S (rationalCopy F) x (rational F hx).val :=
  read_spec (F := F) (rational_isFunction F) hx

theorem rational_pair (ha : a ∈ integersTA) (hb : b ∈ intNonzeroTA)
    (hx : ratClass (ZFSet.pair a b) ∈ rationalsTA) :
    rational F hx = fraction F ⟨a, b, ha, hb⟩ :=
  read_eq (rational_isFunction F) hx (descend_value
    (p := fun t : Fraction => ratClass t.pair) (f := fraction F) ⟨a, b, ha, hb⟩ hx)

theorem rational_clear (ha : a ∈ integersTA) (hb : b ∈ intNonzeroTA)
    (hx : ratClass (ZFSet.pair a b) ∈ rationalsTA) :
    rational F hx * integer F (mem_intNonzeroTA_iff.mp hb).1 = integer F ha := by
  rw [rational_pair F ha hb]
  exact fraction_clear F _

theorem rational_integer (ha : a ∈ integersTA) (hx : x ∈ rationalsTA)
    (h : ZFSet.pair a x ∈ ratEmbedGraph) : rational F hx = integer F ha := by
  obtain ⟨_, _, _, rfl⟩ := mem_ratEmbedGraph.mp h
  have e := rational_clear F ha intOne_mem_intNonzeroTA hx
  rw [integer_one, times_one] at e
  exact e

theorem rational_zero : rational F ratZero_mem_rationalsTA = 0 :=
  (rational_integer F intZero_mem_integersTA _ ratEmbedGraph_zero).trans (integer_zero F)

theorem rational_one : rational F ratOne_mem_rationalsTA = 1 :=
  (rational_integer F intOne_mem_integersTA _ ratEmbedGraph_one).trans (integer_one F)

theorem rational_add (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (hz : z ∈ rationalsTA)
    (h : RatAdd x y z) : rational F hz = rational F hx + rational F hy := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_ratClass_pair_of_mem hx
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_ratClass_pair_of_mem hy
  have bi := (mem_intNonzeroTA_iff.mp hb).1
  have di := (mem_intNonzeroTA_iff.mp hd).1
  obtain ⟨ad, had, mad⟩ := intMul_exists ha di
  obtain ⟨bc, hbc, mbc⟩ := intMul_exists bi hc
  obtain ⟨s, hs, add⟩ := intAdd_exists had hbc
  obtain ⟨p, hp, mp⟩ := intMul_exists bi di
  obtain rfl := (ratAddGraph_classes_value_iff ha hb hc hd mad mbc add mp).mp h
  have pn := intNonzero_mul_closed hb hd mp
  apply times_cancel (denominator_ne F pn)
  rw [rational_clear F hs pn, integer_mul F bi di hp mp, plus_times, ← times_assoc,
    rational_clear F ha hb, ← times_assoc, times_swap (rational F hy), rational_clear F hc hd,
    integer_add F had hbc hs add, integer_mul F ha di had mad, integer_mul F bi hc hbc mbc,
    times_comm (integer F bi)]

theorem rational_mul (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (hz : z ∈ rationalsTA)
    (h : RatMul x y z) : rational F hz = rational F hx * rational F hy := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_ratClass_pair_of_mem hx
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_ratClass_pair_of_mem hy
  have bi := (mem_intNonzeroTA_iff.mp hb).1
  have di := (mem_intNonzeroTA_iff.mp hd).1
  obtain ⟨ac, hac, mac⟩ := intMul_exists ha hc
  obtain ⟨p, hp, mp⟩ := intMul_exists bi di
  obtain rfl := (ratMulGraph_classes_value_iff ha hb hc hd mac mp).mp h
  have pn := intNonzero_mul_closed hb hd mp
  apply times_cancel (denominator_ne F pn)
  rw [rational_clear F hac pn, integer_mul F bi di hp mp, times_four,
    rational_clear F ha hb, rational_clear F hc hd, integer_mul F ha hc hac mac]

theorem rational_le (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) :
    RatLE x y ↔ rational F hx ≤ rational F hy := by
  obtain ⟨a, n, ha, _, bn, rfl⟩ := TA_LEM_00013_positive_denominator hx
  obtain ⟨c, m, hc, _, dn, rfl⟩ := TA_LEM_00013_positive_denominator hy
  have bi := intPositiveForm_mem_integersTA.{u} n
  have di := intPositiveForm_mem_integersTA.{u} m
  have hb := mem_intNonzeroTA_of_positive bi bn
  have hd := mem_intNonzeroTA_of_positive di dn
  have bpos := (integer_lt F intZero_mem_integersTA bi).mp bn
  have dpos := (integer_lt F intZero_mem_integersTA di).mp dn
  rw [integer_zero] at bpos dpos
  obtain ⟨ad, had, mad⟩ := intMul_exists ha di
  obtain ⟨bc, hbc, mbc⟩ := intMul_exists bi hc
  rw [TA_PRO_00064_ratLE_classes_iff ha hb hc hd bn dn mad mbc, integer_le F had hbc,
    integer_mul F ha di had mad, integer_mul F bi hc hbc mbc, times_comm (integer F bi),
    ← scale (rational F hx) (rational F hy) bpos, ← scale (rational F hx * integer F bi) _ dpos,
    rational_clear F ha hb, times_swap (rational F hy), rational_clear F hc hd]

end

end TratadoAnalisis.Chapter12
