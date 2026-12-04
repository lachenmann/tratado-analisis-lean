import TratadoAnalisis.Cauchy

/-! Enunciados de incompletitud desde la interfaz pública de Cauchy. -/

universe u

open TratadoAnalisis.Cauchy.Bisection
open TratadoAnalisis.Cauchy.CauchySequences
open TratadoAnalisis.Cauchy.RationalConvergence
open TratadoAnalisis.Cauchy.SequentialIncompleteness
open TratadoAnalisis.Rationals.Construction

example : (lowerBisection : ZFSet.{u}) ∈ cauchySequences ∧
    ∀ l : ZFSet.{u}, l ∈ rationalsTA → ¬ RationalConverges lowerBisection l :=
  TA_THM_00061_bisection_cauchy_no_limit

example : ¬ RationalSequentialComplete.{u} :=
  TA_COR_00029_rational_not_sequentially_complete

/-! La equivalencia se verifica desde el mismo import público. -/

open TratadoAnalisis.Cauchy
open TratadoAnalisis.Cauchy.SequenceOperations
open TratadoAnalisis.Rationals.Additive

example (a b : RationalCauchySequence.{u}) :
    CauchyEquivalent a b ↔ RationalConverges (seqSub a.val b.val) ratZero :=
  Iff.rfl

example : Equivalence CauchyEquivalent.{u} := cauchyEquivalent_equivalence

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence

/-- info: 'TratadoAnalisis.Cauchy.CauchyEquivalent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyEquivalent

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_refl

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_symm

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_trans

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_equivalence

/-! La suma usa el grafo puntual existente y respeta la equivalencia. -/

example {a b : ZFSet.{u}} (ha : a ∈ cauchySequences) (hb : b ∈ cauchySequences) :
    seqAdd a b ∈ cauchySequences :=
  seqAdd_mem_cauchySequences ha hb

example (a b : RationalCauchySequence.{u}) : (a.add b).val = seqAdd a.val b.val := rfl

example {a a' b b' : RationalCauchySequence.{u}}
    (ha : CauchyEquivalent a a') (hb : CauchyEquivalent b b') :
    CauchyEquivalent (a.add b) (a'.add b') :=
  cauchyEquivalent_add_congr ha hb

/-- info: 'TratadoAnalisis.Cauchy.seqAdd_mem_cauchySequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seqAdd_mem_cauchySequences

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.add

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_add_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_add_congr

/-! Las clases conjuntistas y la suma inducida están en la API pública. -/

example (a b : RationalCauchySequence.{u}) :
    b.val ∈ (CauchyQuotient.ofSequence a).val ↔ CauchyEquivalent b a :=
  mem_cauchyClass_iff

example (C : ZFSet.{u}) :
    C ∈ cauchyQuotientTA ↔ ∃ a : RationalCauchySequence.{u},
      C = (CauchyQuotient.ofSequence a).val :=
  mem_cauchyQuotientTA_iff

example : Function.Surjective
    (CauchyQuotient.ofSequence : RationalCauchySequence.{u} → CauchyQuotient.{u}) :=
  CauchyQuotient.ofSequence_surjective

example (a b : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence a = CauchyQuotient.ofSequence b ↔ CauchyEquivalent a b :=
  CauchyQuotient.ofSequence_eq_iff

example (a b : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).add (CauchyQuotient.ofSequence b) =
      CauchyQuotient.ofSequence (a.add b) :=
  CauchyQuotient.add_ofSequence a b

/-- info: 'TratadoAnalisis.Cauchy.cauchyClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyClass

/-- info: 'TratadoAnalisis.Cauchy.mem_cauchyClass_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_cauchyClass_iff

/-- info: 'TratadoAnalisis.Cauchy.cauchyQuotientTA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyQuotientTA

/-- info: 'TratadoAnalisis.Cauchy.mem_cauchyQuotientTA_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_cauchyQuotientTA_iff

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_surjective

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_eq_iff

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_ofSequence

/-! El producto conserva la condición de Cauchy y se calcula sobre representantes. -/

example {a b : ZFSet.{u}} (ha : a ∈ cauchySequences) (hb : b ∈ cauchySequences) :
    seqMul a b ∈ cauchySequences :=
  seqMul_mem_cauchySequences ha hb

example (a b : RationalCauchySequence.{u}) : (a.mul b).val = seqMul a.val b.val := rfl

example {a a' b b' : RationalCauchySequence.{u}}
    (ha : CauchyEquivalent a a') (hb : CauchyEquivalent b b') :
    CauchyEquivalent (a.mul b) (a'.mul b') :=
  cauchyEquivalent_mul_congr ha hb

example (a b : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).mul (CauchyQuotient.ofSequence b) =
      CauchyQuotient.ofSequence (a.mul b) :=
  CauchyQuotient.mul_ofSequence a b

/-- info: 'TratadoAnalisis.Cauchy.seqMul_mem_cauchySequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seqMul_mem_cauchySequences

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.mul

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_mul_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_mul_congr

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_ofSequence

/-! Cero, unidad, opuesto, sustracción y leyes de anillo desde el import público. -/

open TratadoAnalisis.Rationals.Multiplicative

example : (CauchyQuotient.zero : CauchyQuotient.{u}) =
    CauchyQuotient.ofSequence (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA) :=
  rfl

example : (CauchyQuotient.one : CauchyQuotient.{u}) =
    CauchyQuotient.ofSequence (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA) :=
  rfl

example {a : ZFSet.{u}} (ha : a ∈ cauchySequences) : seqNeg a ∈ cauchySequences :=
  seqNeg_mem_cauchySequences ha

example {a b : RationalCauchySequence.{u}} (h : CauchyEquivalent a b) :
    CauchyEquivalent a.neg b.neg :=
  cauchyEquivalent_neg_congr h

example (a b : RationalCauchySequence.{u}) : (a.sub b).val = seqSub a.val b.val := rfl

example (a : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).neg = CauchyQuotient.ofSequence a.neg :=
  CauchyQuotient.neg_ofSequence a

example (a b : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).sub (CauchyQuotient.ofSequence b) =
      CauchyQuotient.ofSequence (a.sub b) :=
  CauchyQuotient.sub_ofSequence a b

example : (CauchyQuotient.zero : CauchyQuotient.{u}) ≠ CauchyQuotient.one :=
  CauchyQuotient.zero_ne_one

example (x : CauchyQuotient.{u}) : x.mul CauchyQuotient.zero = CauchyQuotient.zero :=
  CauchyQuotient.mul_zero x

example (x y z : CauchyQuotient.{u}) :
    x.mul (y.add z) = (x.mul y).add (x.mul z) :=
  CauchyQuotient.commutative_ring_package.2.2.1 x y z

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.constant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.constant

/-- info: 'TratadoAnalisis.Cauchy.seqNeg_mem_cauchySequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seqNeg_mem_cauchySequences

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.neg

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_neg_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_neg_congr

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.sub

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.zero

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.one

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.neg

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.neg_ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.neg_ofSequence

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.sub

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.sub_ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.sub_ofSequence

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.zero_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.zero_ne_one

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_assoc

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_comm

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_zero

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.zero_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.zero_add

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_neg

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.neg_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.neg_add

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_assoc

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_comm

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_one

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.one_mul

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_zero

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.zero_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.zero_mul

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_add

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_mul

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.commutative_ring_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.commutative_ring_package

/-! Nulidad, recíproco seguro y cuerpo de Cauchy. -/

example (a : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence a = CauchyQuotient.zero ↔ RationalConverges a.val ratZero :=
  CauchyQuotient.ofSequence_eq_zero_iff a

example (em : ∀ p : Prop, p ∨ ¬p) (a : RationalCauchySequence.{u})
    (ha : CauchyQuotient.ofSequence a ≠ CauchyQuotient.zero) :
    EventuallySeparatedFromZero a.val :=
  eventuallySeparatedFromZero_of_ne_zero em a ha

example : RatSafeInv (ratZero : ZFSet.{u}) ratZero := Or.inr ⟨rfl, rfl⟩

example {q : ZFSet.{u}} (hq : q ∈ cauchySequences) (hsep : EventuallySeparatedFromZero q) :
    safeReciprocal q ∈ cauchySequences :=
  safeReciprocal_mem_cauchySequences hq hsep

example (em : ∀ p : Prop, p ∨ ¬p) (a : RationalCauchySequence.{u})
    (ha : CauchyQuotient.ofSequence a ≠ CauchyQuotient.zero) :
    (CauchyQuotient.inv em (CauchyQuotient.Nonzero.ofClass (CauchyQuotient.ofSequence a) ha)).toClass =
      CauchyQuotient.ofSequence (a.reciprocal em ha) :=
  CauchyQuotient.inv_ofSequence em a ha

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.Nonzero.{u}) :
    x.toClass.mul (CauchyQuotient.inv em x).toClass = CauchyQuotient.one ∧
      (CauchyQuotient.inv em x).toClass.mul x.toClass = CauchyQuotient.one :=
  CauchyQuotient.inverse_law em x

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) (hx : x ≠ CauchyQuotient.zero) :
    ∃ y : CauchyQuotient.{u}, y ≠ CauchyQuotient.zero ∧
      x.mul y = CauchyQuotient.one ∧ y.mul x = CauchyQuotient.one :=
  (CauchyQuotient.field_package.{u} em).2.2 x hx

/-- info: 'TratadoAnalisis.Cauchy.tail_index_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_index_trans

/-- info: 'TratadoAnalisis.Cauchy.ratAbs_mul_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratAbs_mul_rel

/-- info: 'TratadoAnalisis.Cauchy.ratAbs_mul_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratAbs_mul_small

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.CommutativeRingLaws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.CommutativeRingLaws

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_eq_zero_iff

/-- info: 'TratadoAnalisis.Cauchy.EventuallySeparatedFromZero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EventuallySeparatedFromZero

/-- info: 'TratadoAnalisis.Cauchy.eventuallySeparatedFromZero_of_not_converges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallySeparatedFromZero_of_not_converges

/-- info: 'TratadoAnalisis.Cauchy.eventuallySeparatedFromZero_of_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallySeparatedFromZero_of_ne_zero

/-- info: 'TratadoAnalisis.Cauchy.RatSafeInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RatSafeInv

/-- info: 'TratadoAnalisis.Cauchy.ratInv_of_safeInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratInv_of_safeInv

/-- info: 'TratadoAnalisis.Cauchy.safeReciprocal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safeReciprocal

/-- info: 'TratadoAnalisis.Cauchy.safeReciprocal_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safeReciprocal_mem

/-- info: 'TratadoAnalisis.Cauchy.safeReciprocal_value_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safeReciprocal_value_iff

/-- info: 'TratadoAnalisis.Cauchy.eventually_mul_safeReciprocal_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_mul_safeReciprocal_one

/-- info: 'TratadoAnalisis.Cauchy.mul_safeReciprocal_equivalent_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_safeReciprocal_equivalent_one

/-- info: 'TratadoAnalisis.Cauchy.safeReciprocal_mem_cauchySequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms safeReciprocal_mem_cauchySequences

/-- info: 'TratadoAnalisis.Cauchy.RationalCauchySequence.reciprocal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RationalCauchySequence.reciprocal

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.inverse_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.inverse_unique

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.inverse_exists_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.inverse_exists_unique

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.nonzeroTA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.nonzeroTA

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mem_nonzeroTA_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mem_nonzeroTA_iff

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.Nonzero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.Nonzero

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.Nonzero.toClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.Nonzero.toClass

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.Nonzero.toClass_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.Nonzero.toClass_ne_zero

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.Nonzero.ofClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.Nonzero.ofClass

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.inv

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.inverse_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.inverse_law

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.inv_ofSequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.inv_ofSequence

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.field_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.field_package

/-! Comparación asintótica, signo eventual y orden en las clases de Cauchy. -/

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.Cauchy.RationalSequences
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.TotalOrder

example (a b : RationalCauchySequence.{u}) :
    AsymptoticLE a b ↔
      ∀ e : ZFSet.{u}, e ∈ rationalsTA → RatLT ratZero e →
        ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
          ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
            ∀ x y s : ZFSet.{u}, SequenceValue a.val n x → SequenceValue b.val n y →
              RatAdd y e s → RatLT x s :=
  Iff.rfl

example (a b : RationalCauchySequence.{u}) :
    AsymptoticLE a b ∧ AsymptoticLE b a ↔ CauchyEquivalent a b :=
  asymptoticLE_antisymm_iff

example {a a' b b' : RationalCauchySequence.{u}}
    (ha : CauchyEquivalent a a') (hb : CauchyEquivalent b b') :
    AsymptoticLE a b ↔ AsymptoticLE a' b' :=
  asymptoticLE_congr ha hb

example {q : ZFSet.{u}} (hq : RationalCauchy q) (hsep : EventuallySeparatedFromZero q) :
    EventualPositiveMargin q ∨ EventualNegativeMargin q :=
  eventual_sign_dichotomy hq hsep

example (a b : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).le (CauchyQuotient.ofSequence b) ↔ AsymptoticLE a b :=
  CauchyQuotient.ofSequence_le_iff

example (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) : x.le y ∨ y.le x :=
  (CauchyQuotient.total_order_package.{u} em).2.2.2 x y

example (em : ∀ p : Prop, p ∨ ¬p) (a b : RationalCauchySequence.{u}) :
    (CauchyQuotient.ofSequence a).lt (CauchyQuotient.ofSequence b) ↔
      ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧ ∃ N : ZFSet.{u},
        N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
          ∀ x y s : ZFSet.{u}, SequenceValue a.val n x → SequenceValue b.val n y →
            RatAdd x d s → RatLT s y :=
  CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin em

/-- info: 'TratadoAnalisis.Cauchy.CloseAtSameIndex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CloseAtSameIndex

/-- info: 'TratadoAnalisis.Cauchy.cauchyEquivalent_iff_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEquivalent_iff_close

/-- info: 'TratadoAnalisis.Cauchy.withinDistance_neg_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinDistance_neg_pair

/-- info: 'TratadoAnalisis.Cauchy.AsymptoticLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AsymptoticLE

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_refl

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_trans

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_of_equivalent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_of_equivalent

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_antisymm_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_antisymm_iff

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_congr

/-- info: 'TratadoAnalisis.Cauchy.EventualPositiveMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EventualPositiveMargin

/-- info: 'TratadoAnalisis.Cauchy.EventualNegativeMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EventualNegativeMargin

/-- info: 'TratadoAnalisis.Cauchy.eventual_sign_dichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_sign_dichotomy

/-- info: 'TratadoAnalisis.Cauchy.eventual_sign_margins_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_sign_margins_disjoint

/-- info: 'TratadoAnalisis.Cauchy.EventualStrictMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EventualStrictMargin

/-- info: 'TratadoAnalisis.Cauchy.margin_of_positive_difference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms margin_of_positive_difference

/-- info: 'TratadoAnalisis.Cauchy.margin_reverse_of_negative_difference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms margin_reverse_of_negative_difference

/-- info: 'TratadoAnalisis.Cauchy.eventualStrictMargin_or_reverse_of_not_equivalent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventualStrictMargin_or_reverse_of_not_equivalent

/-- info: 'TratadoAnalisis.Cauchy.asymptoticLE_of_eventualStrictMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms asymptoticLE_of_eventualStrictMargin

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.le

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_le_iff

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.le_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.le_refl

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.le_antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.le_antisymm

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.le_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.le_trans

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.le_total

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.total_order_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.total_order_package

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.lt

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_lt_of_eventualStrictMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_lt_of_eventualStrictMargin

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin

/-! Copia canónica de los racionales en el cociente de Cauchy. -/

open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Rationals.Field
open TratadoAnalisis.Rationals.OrderDefinition
open TratadoAnalisis.Rationals.Signs

example (q : ZFSet.{u}) (hq : q ∈ rationalsTA) :
    rationalEmbedding q hq =
      CauchyQuotient.ofSequence (RationalCauchySequence.constant q hq) :=
  rfl

example :
    IsFuncFoundational rationalsTA cauchyQuotientTA (rationalEmbeddingGraph : ZFSet.{u}) :=
  rationalEmbeddingGraph_isFunc

example (q : ZFSet.{u}) (hq : q ∈ rationalsTA) :
    ZFSet.pair q (rationalEmbedding q hq).val ∈ rationalEmbeddingGraph :=
  rationalEmbeddingGraph_value q hq

example {q r : ZFSet.{u}} (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    rationalEmbedding q hq = rationalEmbedding r hr ↔ q = r :=
  rationalEmbedding_eq_iff hq hr

example {q r s : ZFSet.{u}} (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA)
    (hs : s ∈ rationalsTA) (h : RatAdd q r s) :
    (rationalEmbedding q hq).add (rationalEmbedding r hr) = rationalEmbedding s hs :=
  rationalEmbedding_add hq hr hs h

example {q r s : ZFSet.{u}} (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA)
    (hs : s ∈ rationalsTA) (h : RatSub q r s) :
    (rationalEmbedding q hq).sub (rationalEmbedding r hr) = rationalEmbedding s hs :=
  rationalEmbedding_sub hq hr hs h

example (em : ∀ p : Prop, p ∨ ¬p) {q r : ZFSet.{u}} (hq : q ∈ ratNonzeroTA)
    (hi : RatInv q r) :
    (CauchyQuotient.inv em (CauchyQuotient.Nonzero.ofClass
      (rationalEmbedding q (mem_ratNonzeroTA_iff.mp hq).1)
      (rationalEmbedding_ne_zero (mem_ratNonzeroTA_iff.mp hq).1 (mem_ratNonzeroTA_iff.mp hq).2))).toClass =
    rationalEmbedding r (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hi)).1 :=
  rationalEmbedding_inv em hq hi

example (em : ∀ p : Prop, p ∨ ¬p) (q r : ZFSet.{u})
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLT q r ↔ (rationalEmbedding q hq).lt (rationalEmbedding r hr) :=
  rationalEmbedding_lt_iff em q r hq hr

example (q r : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLE q r ↔ (rationalEmbedding q hq).le (rationalEmbedding r hr) :=
  rationalEmbedding_le_iff q r hq hr

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_eq_iff

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbeddingGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbeddingGraph

/-- info: 'TratadoAnalisis.Cauchy.mem_rationalEmbeddingGraph_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_rationalEmbeddingGraph_iff

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbeddingGraph_isFunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbeddingGraph_isFunc

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbeddingGraph_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbeddingGraph_value

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_zero

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_one

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_add

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_mul

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_neg

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_sub

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_ne_zero

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_inv

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_lt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_lt_iff

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_le_iff

/-! Cuerpo ordenado de Cauchy e incrustación de los racionales (§9.10). -/

example {x y z : CauchyQuotient.{u}} (hxy : x.le y) : (x.add z).le (y.add z) :=
  CauchyQuotient.add_le_add_right hxy z

example {x y : CauchyQuotient.{u}} (hx : CauchyQuotient.zero.le x)
    (hy : CauchyQuotient.zero.le y) : CauchyQuotient.zero.le (x.mul y) :=
  CauchyQuotient.mul_nonneg hx hy

example (em : ∀ p : Prop, p ∨ ¬p) : CauchyQuotient.OrderedFieldLaws.{u} :=
  CauchyQuotient.ordered_field_package em

example (em : ∀ p : Prop, p ∨ ¬p) (q r : ZFSet.{u})
    (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) :
    RatLE q r ↔ (rationalEmbedding q hq).le (rationalEmbedding r hr) := by
  obtain ⟨_, _, _, _, _, _, _, _, horder⟩ := rationalEmbedding_ordered_field.{u} em
  exact horder q r hq hr

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.add_le_add_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.add_le_add_right

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.mul_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.mul_nonneg

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.OrderedFieldLaws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.OrderedFieldLaws

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.ordered_field_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.ordered_field_package

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_ordered_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_ordered_field

/-! Sucesiones en el cuerpo de Cauchy y criterio racional (§10.1). -/

example {s : ZFSet.{u}} :
    s ∈ cauchyRealSequences ↔
      TratadoAnalisis.Foundations.FunctionTriple.IsFunctionTriple omegaTA cauchyQuotientTA s :=
  mem_cauchyRealSequences_iff

example {s n : ZFSet.{u}} (hs : s ∈ cauchyRealSequences) (hn : n ∈ omegaTA) :
    ∃! x : ZFSet.{u}, x ∈ cauchyQuotientTA ∧ CauchyRealSequenceValue s n x :=
  cauchyRealSequenceValue_exists_unique hs hn

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    ∃! a : CauchyQuotient.{u}, x.IsAbsoluteValue a :=
  CauchyQuotient.absoluteValue_exists_unique em x

example {s : ZFSet.{u}} (hs : IsCauchyInQuotient s)
    (e : CauchyQuotient.{u}) (he : CauchyQuotient.zero.lt e) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
      ∀ m n : ZFSet.{u}, m ∈ omegaTA → n ∈ omegaTA → NatLETA N m → NatLETA N n →
        ∀ x y : CauchyQuotient.{u},
          CauchyRealSequenceValue s m x.val → CauchyRealSequenceValue s n y.val →
          ∃ a : CauchyQuotient.{u}, (x.sub y).IsAbsoluteValue a ∧ a.lt e :=
  hs.2 e he

example (em : ∀ p : Prop, p ∨ ¬p) (e : CauchyQuotient.{u}) (he : CauchyQuotient.zero.lt e) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RatLT ratZero q ∧
      CauchyQuotient.zero.lt (rationalEmbedding q hq) ∧ (rationalEmbedding q hq).lt e :=
  rational_positive_scale_below em e he

example (em : ∀ p : Prop, p ∨ ¬p) (s : ZFSet.{u}) :
    IsCauchyInQuotient s ↔
      s ∈ cauchyRealSequences ∧
      ∀ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RatLT ratZero q →
        ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ CauchyRealTailWithin s N (rationalEmbedding q hq) :=
  isCauchyInQuotient_iff_rational em

/-- info: 'TratadoAnalisis.Cauchy.cauchyRealSequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyRealSequences

/-- info: 'TratadoAnalisis.Cauchy.mem_cauchyRealSequences_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_cauchyRealSequences_iff

/-- info: 'TratadoAnalisis.Cauchy.CauchyRealSequenceValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyRealSequenceValue

/-- info: 'TratadoAnalisis.Cauchy.cauchyRealSequenceValue_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyRealSequenceValue_mem

/-- info: 'TratadoAnalisis.Cauchy.cauchyRealSequenceValue_exists_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyRealSequenceValue_exists_unique

/-- info: 'TratadoAnalisis.Cauchy.cauchyRealSequenceValue_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyRealSequenceValue_unique

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.IsAbsoluteValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.IsAbsoluteValue

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.absoluteValue_exists_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.absoluteValue_exists_unique

/-- info: 'TratadoAnalisis.Cauchy.CauchyRealTailWithin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyRealTailWithin

/-- info: 'TratadoAnalisis.Cauchy.IsCauchyInQuotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCauchyInQuotient

/-- info: 'TratadoAnalisis.Cauchy.rational_positive_scale_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_positive_scale_below

/-- info: 'TratadoAnalisis.Cauchy.isCauchyInQuotient_iff_rational' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCauchyInQuotient_iff_rational

/-! Enumeración y aproximantes racionales canónicos (§10.2). -/

open TratadoAnalisis.Foundations.FunctionTriple

example (a b : Nat) : pairCode a b = (a + b) * (a + b) + a := rfl

example (a b : Nat) : pairDecode (pairCode a b) = (a, b) :=
  pairDecode_pairCode a b

example : pairDecode 3 = (0, 0) := by decide

example {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ SequenceValue rationalEnumerationSequence N q :=
  rationalEnumerationSequence_surjective hq

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃ q : ZFSet.{u}, ∃ hq : q ∈ rationalsTA,
      RationalApproximationWithin x (rationalEmbedding e he) q hq :=
  rational_approximation_exists em x e he hpos

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃ k : Nat, IsLeastApproximationIndex x (rationalEmbedding e he) k ∧
      rationalApproximation em x he = ⟨rationalEnumeration k, rationalEnumeration_mem k⟩ :=
  rationalApproximation_at_least_index em x he hpos

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (h : RatLE e ratZero) :
    (rationalApproximation em x he).val = ratZero :=
  rationalApproximation_of_nonpositive em x he h

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) :
    ZFSet.pair (ZFSet.pair x.val e) (rationalApproximation em x he).val ∈
      rationalApproximationGraph em :=
  (mem_rationalApproximationGraph_iff em x he).mpr rfl

example (em : ∀ p : Prop, p ∨ ¬p) {s t n e q : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (ht : t ∈ rationalSequences)
    (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}} (hx : CauchyRealSequenceValue s n x.val)
    (hv : SequenceValue t n e) (hepos : RatLT ratZero e)
    (hq : SequenceValue (rationalApproximationSequence em s t) n q) :
    ∃ (he : e ∈ rationalsTA) (hq' : q ∈ rationalsTA),
      RationalApproximationWithin x (rationalEmbedding e he) q hq' :=
  rationalApproximationSequence_correct em hs ht hn hx hv hepos hq

/-- info: 'TratadoAnalisis.Cauchy.rationalEnumeration_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEnumeration_surjective

/-- info: 'TratadoAnalisis.Cauchy.rationalEnumerationSequence_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEnumerationSequence_surjective

/-- info: 'TratadoAnalisis.Cauchy.rational_approximation_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_approximation_exists

/-- info: 'TratadoAnalisis.Cauchy.rationalApproximation_at_least_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalApproximation_at_least_index

/-- info: 'TratadoAnalisis.Cauchy.rationalApproximationGraph_isFunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalApproximationGraph_isFunc

/-- info: 'TratadoAnalisis.Cauchy.rationalApproximationSequence_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalApproximationSequence_correct

/-! Escala racional y diagonal de una sucesión de clases (§10.3). -/

open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Rationals.NatEmbedding
open TratadoAnalisis.Rationals.AbsoluteValue

example (n : Nat) :
    RatInv (natRational (natEncode (n + 1) : ZFSet.{u})) (rationalScale n) :=
  rationalScale_inverse n

example (n : Nat) :
    SequenceValue rationalScaleSequence (natEncode n : ZFSet.{u}) (rationalScale n) :=
  (rationalScaleSequence_value_iff n).mpr rfl

example : RationalConverges (rationalScaleSequence : ZFSet.{u}) ratZero :=
  rationalScaleSequence_converges_zero

example {q a : ZFSet.{u}} (hq : q ∈ rationalsTA) (ha : a ∈ rationalsTA) (h : RatAbs q a) :
    (rationalEmbedding q hq).IsAbsoluteValue (rationalEmbedding a ha) :=
  rationalEmbedding_abs hq ha h

example (em : ∀ p : Prop, p ∨ ¬p) {s n e q : ZFSet.{u}} (hs : s ∈ cauchyRealSequences)
    (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}} (hx : CauchyRealSequenceValue s n x.val)
    (hscale : SequenceValue rationalScaleSequence n e) (he : e ∈ rationalsTA) :
    SequenceValue (diagC em s) n q ↔ q = (rationalApproximation em x he).val :=
  diagC_value_iff em hs hn hx hscale he

example (em : ∀ p : Prop, p ∨ ¬p) {s n e q : ZFSet.{u}} (hs : s ∈ cauchyRealSequences)
    (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}} (hx : CauchyRealSequenceValue s n x.val)
    (hscale : SequenceValue rationalScaleSequence n e) (hq : SequenceValue (diagC em s) n q) :
    ∃ (he : e ∈ rationalsTA) (hq' : q ∈ rationalsTA),
      RationalApproximationWithin x (rationalEmbedding e he) q hq' :=
  diagC_approximation em hs hn hx hscale hq

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} (hs : IsCauchyInQuotient s) :
    diagC em s ∈ cauchySequences :=
  diagC_mem_cauchySequences em hs

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} (hs : IsCauchyInQuotient s) :
    diagCClass em hs = CauchyQuotient.ofSequence ⟨diagC em s, diagC_mem_cauchySequences em hs⟩ :=
  rfl

/-- info: 'TratadoAnalisis.Cauchy.rationalScale_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalScale_inverse

/-- info: 'TratadoAnalisis.Cauchy.rationalScaleSequence_converges_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalScaleSequence_converges_zero

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_abs

/-- info: 'TratadoAnalisis.Cauchy.diagC_approximation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagC_approximation

/-- info: 'TratadoAnalisis.Cauchy.diagC_mem_cauchySequences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagC_mem_cauchySequences

/-- info: 'TratadoAnalisis.Cauchy.diagCClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagCClass

/-! Convergencia y completitud secuencial del cuerpo de Cauchy (§10.4). -/

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} {L : CauchyQuotient.{u}} :
    ConvergesInQuotient s L ↔ s ∈ cauchyRealSequences ∧
      ∀ (r : ZFSet.{u}) (hr : r ∈ rationalsTA), RatLT ratZero r →
        ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ConvergesWithin s N L (rationalEmbedding r hr) :=
  convergesInQuotient_iff_rational em

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} {L M : CauchyQuotient.{u}}
    (hL : ConvergesInQuotient s L) (hM : ConvergesInQuotient s M) : L = M :=
  convergesInQuotient_unique em hL hM

example {q n r : ZFSet.{u}} (hn : n ∈ omegaTA) (hr : r ∈ rationalsTA)
    (hv : SequenceValue q n r) :
    CauchyRealSequenceValue (embeddedRationalSequence q) n (rationalEmbedding r hr).val :=
  (embeddedRationalSequence_value_iff hn).mpr ⟨r, hr, hv, rfl⟩

example (em : ∀ p : Prop, p ∨ ¬p) (q : RationalCauchySequence.{u}) :
    ConvergesInQuotient (embeddedRationalSequence q.val) (CauchyQuotient.ofSequence q) :=
  embeddedRationalSequence_converges em q

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} (hs : IsCauchyInQuotient s) :
    ConvergesInQuotient s (diagCClass em hs) :=
  converges_to_diagCClass em hs

example (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} (hs : IsCauchyInQuotient s)
    {L : CauchyQuotient.{u}} (hL : ConvergesInQuotient s L) :
    L = diagCClass em hs :=
  diagCClass_unique em hs hL

example (em : ∀ p : Prop, p ∨ ¬p) : CauchySequentialComplete.{u} :=
  cauchy_sequentially_complete em

/-- info: 'TratadoAnalisis.Cauchy.withinClassDistance_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withinClassDistance_triangle

/-- info: 'TratadoAnalisis.Cauchy.rationalApproximationWithin_of_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalApproximationWithin_of_tail

/-- info: 'TratadoAnalisis.Cauchy.convergesInQuotient_iff_rational' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convergesInQuotient_iff_rational

/-- info: 'TratadoAnalisis.Cauchy.convergesInQuotient_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convergesInQuotient_unique

/-- info: 'TratadoAnalisis.Cauchy.embeddedRationalSequence_converges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms embeddedRationalSequence_converges

/-- info: 'TratadoAnalisis.Cauchy.converges_to_diagCClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms converges_to_diagCClass

/-- info: 'TratadoAnalisis.Cauchy.diagCClass_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagCClass_unique

/-- info: 'TratadoAnalisis.Cauchy.cauchy_sequentially_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_sequentially_complete

/-! Arquimedianidad, bisección y supremos conjuntistas (§10.5). -/

example (n : Nat) :
    rationalEmbedding (natRational (natEncode n : ZFSet.{u}))
      (natRational_mem (natEncode_mem_omegaTA n)) = CauchyQuotient.natNumeral n :=
  rationalEmbedding_natNumeral n

example (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    ∃ n : Nat, x.lt (CauchyQuotient.natNumeral n) := cauchy_archimedean em x

example (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u}) (a b : CauchyQuotient.{u})
    (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    ¬ IsUpperBound A (supremumLower em A a b n) ∧
      IsUpperBound A (supremumUpper em A a b n) ∧
      supremumLower em A a b n ≤ supremumUpper em A a b n :=
  supremumBisect_invariants em a b ha hb n

example (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u}) (a b : CauchyQuotient.{u})
    (ha : a.val ∈ A) (hb : IsUpperBound A b) (n : Nat) :
    supremumUpper em A a b n - supremumLower em A a b n = (b-(a-1))*half^n :=
  supremumBisect_width em a b ha hb n

example (em : ∀ p : Prop, p ∨ ¬p) (A : ZFSet.{u}) (a b : CauchyQuotient.{u})
    (ha : a.val ∈ A) (hb : IsUpperBound A b) :
    ∃ L : CauchyQuotient.{u}, ConvergesInQuotient (supremumLowerSequence em A a b) L ∧
      ConvergesInQuotient (supremumUpperSequence em A a b) L :=
  supremumBisect_common_boundary em a b ha hb

example (em : ∀ p : Prop, p ∨ ¬p) : CauchySupremumProperty.{u} :=
  cauchy_supremum_property em

example (em : ∀ p : Prop, p ∨ ¬p) : CauchyQuotient.CompleteOrderedFieldLaws.{u} :=
  CauchyQuotient.complete_ordered_field_package em

/-- info: 'TratadoAnalisis.Cauchy.cauchy_archimedean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_archimedean

/-- info: 'TratadoAnalisis.Cauchy.cauchy_supremum_property' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_supremum_property

/-- info: 'TratadoAnalisis.Cauchy.CauchyQuotient.complete_ordered_field_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CauchyQuotient.complete_ordered_field_package

/-! Completación ordenada y densidad de la copia racional (§10.6). -/

example (em : ∀ p : Prop, p ∨ ¬p) : RationalEmbeddingLaws.{u} :=
  rationalEmbedding_laws em

example (em : ∀ p : Prop, p ∨ ¬p) : IsCauchyOrderedCompletion.{u} :=
  cauchy_ordered_completion em

example : IsCauchyOrderedCompletion.{u} ↔
    CauchyQuotient.CompleteOrderedFieldLaws.{u} ∧ RationalEmbeddingLaws.{u} := Iff.rfl

example (em : ∀ p : Prop, p ∨ ¬p) {x y : CauchyQuotient.{u}} (hxy : x.lt y) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      x.lt (rationalEmbedding q hq) ∧ (rationalEmbedding q hq).lt y :=
  rationalEmbedding_dense em hxy

example (em : ∀ p : Prop, p ∨ ¬p) : CauchySequentialComplete.{u} ∧
    IsCauchyOrderedCompletion.{u} ∧ RationalEmbeddingDense.{u} :=
  cauchy_chapter10_package em

/-- info: 'TratadoAnalisis.Cauchy.cauchy_ordered_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_ordered_completion

/-- info: 'TratadoAnalisis.Cauchy.rationalEmbedding_dense' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rationalEmbedding_dense

/-- info: 'TratadoAnalisis.Cauchy.cauchy_chapter10_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_chapter10_package
