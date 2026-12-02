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
