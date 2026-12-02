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
