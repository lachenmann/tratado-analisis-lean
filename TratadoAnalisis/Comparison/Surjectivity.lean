import TratadoAnalisis.Comparison.BoundarySelector
import TratadoAnalisis.Comparison.Descent

/-! §§11.7.5–6. Recuperación de la cortadura y sobreyectividad por un testigo explícito. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.RationalConvergence Cauchy.RationalSequences Cauchy.CauchySequences
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Naturals.Foundational Naturals.Recursion Integers.Order
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.OrderDefinition
open Rationals.TotalOrder Rationals.NoSupremumSqrtTwo Rationals.Trichotomy
open Rationals.AbsoluteValue Rationals.Signs
open Dedekind.Definition Dedekind.Addition Dedekind.Boundary
open Foundations.UnaryQuotient

/-- La mitad del margen hasta un miembro mayor sirve para toda la cola. -/
theorem cut_subset_lower_seqD {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    α ⊆ lower (seqD α) := by
  intro q hq
  have ca := TA_PRO_00079_mem_dedekindCuts_iff.mp hα
  obtain ⟨r, hr, hqr⟩ := ca.2.2.2.2 q hq
  have hQ := ca.1 hq
  have hR := ca.1 hr
  obtain ⟨d, hd, hsub⟩ := ratSub_exists hR hQ
  obtain ⟨e, he, hp, hee⟩ := positive_half hd (ratSub_positive hR hQ hqr hsub)
  obtain ⟨N, hN, ht⟩ := rationalScale_eventually_lt he hp
  refine ZFSet.mem_sep.mpr ⟨hQ, e, he, hp, N, hN, ?_⟩
  intro n hn hNn y s hy hs
  obtain ⟨h, ⟨_, hv⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hn
  have hyQ := ca.1 (seqD_boundary hα hn hv hy).1
  have hsQ := funcFoundational_value_mem ratAddGraph_isFunc hs
  obtain ⟨z, _, hz⟩ := ratAdd_exists hyQ he
  have hrz := member_lt_seqD_add hα hr hn hv hy he (ht n hn hNn h hv) hz
  obtain ⟨t, _, ht'⟩ := ratAdd_exists hsQ he
  have heq := ratAdd_assoc hQ he he hs ht' hee
    (ratAdd_comm_rel hd hQ (ratSub_add_cancel hR hQ hsub))
  subst t
  exact ratLT_add_cancel_right_local hsQ hyQ he ht' hz hrz

/-- Con la totalidad de la sucesión basta evaluar en el primer índice de la cola. -/
theorem lower_seqD_subset_cut {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA)
    (hseq : seqD α ∈ rationalSequences) : lower (seqD α) ⊆ α := by
  intro q hq
  obtain ⟨hQ, e, he, hp, N, hN, ht⟩ := ZFSet.mem_sep.mp hq
  obtain ⟨x, ⟨hx, hv⟩, _⟩ := sequenceValue_exists_unique hseq hN
  obtain ⟨h, ⟨_, hh⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hN
  have hxa := (seqD_boundary hα hN hh hv).1
  obtain ⟨s, hs, hsum⟩ := ratAdd_exists hQ he
  have hqs := ratLT_add_left_local ratZero_mem_rationalsTA he hQ hp (add_zero_right_rel hQ) hsum
  have hqx := ratLE_lt_trans hQ hs hx hqs.1 (ht N hN (natLE_refl_local hN) x s hv hsum)
  exact (TA_PRO_00079_mem_dedekindCuts_iff.mp hα).2.2.2.1 x hxa q hQ hqx

theorem lower_seqD_eq (em : ∀ p : Prop, p ∨ ¬p) {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    lower (seqD α) = α :=
  TA_THM_00001_zfset_eq_iff_subset.mpr
    ⟨lower_seqD_subset_cut hα (seqD_mem em hα), cut_subset_lower_seqD hα⟩

theorem phi_seqD (em : ∀ p : Prop, p ∨ ¬p) {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    phi (CauchyQuotient.ofSequence ⟨seqD α, seqD_mem_cauchySequences em hα⟩) = α :=
  (phi_ofSequence em _).trans (lower_seqD_eq em hα)

theorem phiFunction_surjective (em : ∀ p : Prop, p ∨ ¬p) :
    SurjectiveTriple cauchyQuotientTA dedekindCutsTA phiFunction.{u} := by
  refine ⟨phiFunction_isFunction em, ?_⟩
  intro α hα
  let x := CauchyQuotient.ofSequence ⟨seqD α, seqD_mem_cauchySequences em hα⟩
  exact ⟨x.val, x.property, (phiFunction_value_iff em x).mpr (phi_seqD em hα).symm⟩

end TratadoAnalisis.Comparison
