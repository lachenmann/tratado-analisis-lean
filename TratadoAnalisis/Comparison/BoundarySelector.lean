import TratadoAnalisis.Dedekind.Boundary
import TratadoAnalisis.Cauchy.RationalEnumeration
import TratadoAnalisis.Cauchy.RationalScale
import TratadoAnalisis.Cauchy.CauchySequences

/-! §§11.7.1–4. El selector toma el primer índice de frontera de la
enumeración fija. La sucesión aplica ese grafo a las precisiones de §10.3. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Cauchy.RationalConvergence Cauchy.RationalSequences Cauchy.CauchySequences
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Naturals.Foundational Naturals.Recursion Integers.Order
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.OrderDefinition
open Rationals.TotalOrder Rationals.NoSupremumSqrtTwo Rationals.Trichotomy
open Rationals.AbsoluteValue Rationals.Signs
open Dedekind.Definition Dedekind.Addition Dedekind.Boundary

def AtBoundary (α h q : ZFSet.{u}) : Prop :=
  q ∈ α ∧ ∃ t : ZFSet.{u}, RatAdd q h t ∧ t ∉ α

def boundaryIndices (α h : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun k => ∃ q, SequenceValue rationalEnumerationSequence k q ∧ AtBoundary α h q)
    omegaTA

theorem mem_boundaryIndices_iff {α h k : ZFSet.{u}} :
    k ∈ boundaryIndices α h ↔ k ∈ omegaTA ∧
      ∃ q, SequenceValue rationalEnumerationSequence k q ∧ AtBoundary α h q :=
  ZFSet.mem_sep

theorem boundaryIndices_inhabited (em : ∀ p : Prop, p ∨ ¬p) {α h : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) (hh : h ∈ rationalsTA) (hp : RatLT ratZero h) :
    ∃ k, k ∈ boundaryIndices α h := by
  obtain ⟨q, hq, hout⟩ := TA_LEM_00022_boundary_approximation em hα hh hp
  obtain ⟨k, hk, hv⟩ := rationalEnumerationSequence_surjective
    ((TA_PRO_00079_mem_dedekindCuts_iff.mp hα).1 hq)
  exact ⟨k, mem_boundaryIndices_iff.mpr ⟨hk, q, hv, hq, hout⟩⟩

def LeastBoundaryIndex (α h k : ZFSet.{u}) : Prop :=
  k ∈ boundaryIndices α h ∧ ∀ n ∈ boundaryIndices α h, NatLETA k n

theorem leastBoundaryIndex_unique {α h k n : ZFSet.{u}}
    (hk : LeastBoundaryIndex α h k) (hn : LeastBoundaryIndex α h n) : k = n :=
  natLE_antisymm_local (mem_boundaryIndices_iff.mp hk.1).1 (mem_boundaryIndices_iff.mp hn.1).1
    (hk.2 _ hn.1) (hn.2 _ hk.1)

theorem leastBoundaryIndex_existsUnique (em : ∀ p : Prop, p ∨ ¬p) {α h : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) (hh : h ∈ rationalsTA) (hp : RatLT ratZero h) :
    ∃! k, LeastBoundaryIndex α h k := by
  obtain ⟨n, hn⟩ := boundaryIndices_inhabited em hα hh hp
  obtain ⟨k, _, hk, hmin⟩ := least_natural_index em (fun j => j ∈ boundaryIndices α h)
    ⟨n, (mem_boundaryIndices_iff.mp hn).1, hn⟩
  have hm : LeastBoundaryIndex α h k :=
    ⟨hk, fun j hj => hmin j (mem_boundaryIndices_iff.mp hj).1 hj⟩
  exact ⟨k, hm, fun _ hj => leastBoundaryIndex_unique hj hm⟩

def BoundarySelection (α h q : ZFSet.{u}) : Prop :=
  (RatLT ratZero h ∧ ∃ k, LeastBoundaryIndex α h k ∧ SequenceValue rationalEnumerationSequence k q) ∨
  (RatLE h ratZero ∧ q = ratZero)

private theorem incompatible_sign {h : ZFSet.{u}} (hh : h ∈ rationalsTA)
    (hp : RatLT ratZero h) (hn : RatLE h ratZero) : False :=
  hp.2 (ratLE_antisymm ratZero_mem_rationalsTA hh hp.1 hn)

private theorem selection_unique {α h q r : ZFSet.{u}} (hh : h ∈ rationalsTA)
    (hq : BoundarySelection α h q) (hr : BoundarySelection α h r) : q = r := by
  rcases hq with ⟨hp, i, hi, hv⟩ | ⟨hn, rfl⟩
  · rcases hr with ⟨_, j, hj, hw⟩ | ⟨hn, _⟩
    · have he := leastBoundaryIndex_unique hi hj
      subst j
      exact sequenceValue_unique rationalEnumerationSequence_mem
        (mem_boundaryIndices_iff.mp hi.1).1 hv hw
    · exact (incompatible_sign hh hp hn).elim
  · rcases hr with ⟨hp, _⟩ | ⟨_, rfl⟩
    · exact (incompatible_sign hh hp hn).elim
    · rfl

abbrev selectorDomain : ZFSet.{u} := cartesianProductFoundational dedekindCutsTA rationalsTA

def selD : ZFSet.{u} :=
  functionOfRelation selectorDomain rationalsTA fun p q =>
    ∃ α h, p = ZFSet.pair α h ∧ BoundarySelection α h q

theorem selD_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple selectorDomain rationalsTA selD.{u} := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro p hP
  obtain ⟨α, hα, h, hh, rfl⟩ := (ZFSet.mem_sep.mp hP).2
  have existsQ : ∃ q ∈ rationalsTA, BoundarySelection α h q := by
    rcases TA_PRO_00172_rational_trichotomy ratZero_mem_rationalsTA hh with hp | he | hn
    · obtain ⟨k, hk, _⟩ := leastBoundaryIndex_existsUnique em hα hh hp
      obtain ⟨q, hv, _⟩ := (mem_boundaryIndices_iff.mp hk.1).2
      exact ⟨q, sequenceValue_mem rationalEnumerationSequence_mem hv, Or.inl ⟨hp, k, hk, hv⟩⟩
    · subst h
      exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inr ⟨ratLE_refl ratZero_mem_rationalsTA, rfl⟩⟩
    · exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inr ⟨hn.1, rfl⟩⟩
  obtain ⟨q, hq, hv⟩ := existsQ
  refine ⟨q, ⟨hq, α, h, rfl, hv⟩, ?_⟩
  rintro r ⟨_, a, b, he, hr⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
  exact selection_unique hh hr hv

theorem selD_value_iff {α h q : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) (hh : h ∈ rationalsTA) :
    FunctionValue selectorDomain rationalsTA selD (ZFSet.pair α h) q ↔ BoundarySelection α h q := by
  unfold selD
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, a, b, he, hv⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    exact hv
  · intro hv
    refine ⟨mem_cartesianProductFoundational.mpr ⟨hα, hh⟩, ?_, α, h, rfl, hv⟩
    rcases hv with ⟨_, _, _, hq⟩ | ⟨_, rfl⟩
    · exact sequenceValue_mem rationalEnumerationSequence_mem hq
    · exact ratZero_mem_rationalsTA

theorem selD_nonpositive {α h : ZFSet.{u}} (hα : α ∈ dedekindCutsTA)
    (hh : h ∈ rationalsTA) (hn : RatLE h ratZero) :
    FunctionValue selectorDomain rationalsTA selD (ZFSet.pair α h) ratZero :=
  (selD_value_iff hα hh).mpr (Or.inr ⟨hn, rfl⟩)

theorem selD_correct {α h q : ZFSet.{u}} (hα : α ∈ dedekindCutsTA)
    (hh : h ∈ rationalsTA) (hp : RatLT ratZero h)
    (hv : FunctionValue selectorDomain rationalsTA selD (ZFSet.pair α h) q) : AtBoundary α h q := by
  rcases (selD_value_iff hα hh).mp hv with ⟨_, k, hk, hq⟩ | ⟨hn, _⟩
  · obtain ⟨hw, r, hr, hbound⟩ := mem_boundaryIndices_iff.mp hk.1
    exact (sequenceValue_unique rationalEnumerationSequence_mem hw hr hq) ▸ hbound
  · exact (incompatible_sign hh hp hn).elim

def seqD (α : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation omegaTA rationalsTA fun n q =>
    ∃ h, SequenceValue rationalScaleSequence n h ∧
      FunctionValue selectorDomain rationalsTA selD (ZFSet.pair α h) q

theorem seqD_mem (em : ∀ p : Prop, p ∨ ¬p) {α : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) :
    seqD α ∈ rationalSequences := by
  apply functionOfRelation_mem
  intro n hn
  obtain ⟨h, ⟨hh, hv⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hn
  have hp : ZFSet.pair α h ∈ selectorDomain := mem_cartesianProductFoundational.mpr ⟨hα, hh⟩
  have hf := TA_PRO_00014_mem_functionSpace_iff.mpr (selD_isFunction.{u} em)
  obtain ⟨q, ⟨hq, hs⟩, _⟩ := functionValue_exists_unique hf hp
  refine ⟨q, ⟨hq, h, hv, hs⟩, ?_⟩
  rintro r ⟨_, g, hg, hr⟩
  have he := sequenceValue_unique rationalScaleSequence_mem hn hg hv
  subst g
  exact functionValue_unique hf hp hr hs

theorem seqD_value_iff {α n q h : ZFSet.{u}} (hn : n ∈ omegaTA)
    (hv : SequenceValue rationalScaleSequence n h) :
    SequenceValue (seqD α) n q ↔
      FunctionValue selectorDomain rationalsTA selD (ZFSet.pair α h) q := by
  unfold seqD SequenceValue
  rw [functionOfRelation_value_iff]
  constructor
  · rintro ⟨_, _, g, hg, hr⟩
    have he := sequenceValue_unique rationalScaleSequence_mem hn hg hv
    subst g
    exact hr
  · intro hs
    exact ⟨hn, (functionOfRelation_value_iff.mp hs).2.1, h, hv, hs⟩

theorem seqD_boundary {α n q h : ZFSet.{u}} (hα : α ∈ dedekindCutsTA) (hn : n ∈ omegaTA)
    (hv : SequenceValue rationalScaleSequence n h) (hq : SequenceValue (seqD α) n q) :
    AtBoundary α h q :=
  selD_correct hα (sequenceValue_mem rationalScaleSequence_mem hv)
    (rationalScaleSequence_positive hv) ((seqD_value_iff hn hv).mp hq)

def seqDFunction : ZFSet.{u} :=
  functionOfRelation dedekindCutsTA rationalSequences (fun α s => s = seqD α)

theorem seqDFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple dedekindCutsTA rationalSequences seqDFunction.{u} :=
  ⟨_, rfl, mapGraph_isFunc (fun _ hα => seqD_mem em hα)⟩

theorem seqDFunction_value_iff (em : ∀ p : Prop, p ∨ ¬p) {α s : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) :
    FunctionValue dedekindCutsTA rationalSequences seqDFunction α s ↔ s = seqD α := by
  unfold seqDFunction
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hα, h.symm ▸ seqD_mem em hα, h⟩⟩

/-- Cualquier miembro interior es menor que el término más una precisión
que domine estrictamente la escala en ese índice. -/
theorem member_lt_seqD_add {α x n y h e z : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) (hx : x ∈ α) (hn : n ∈ omegaTA)
    (hv : SequenceValue rationalScaleSequence n h) (hy : SequenceValue (seqD α) n y)
    (he : e ∈ rationalsTA) (hlt : RatLT h e) (hz : RatAdd y e z) : RatLT x z := by
  obtain ⟨hya, t, ht, hout⟩ := seqD_boundary hα hn hv hy
  have ca := TA_PRO_00079_mem_dedekindCuts_iff.mp hα
  have htQ := funcFoundational_value_mem ratAddGraph_isFunc ht
  have hxt := TA_LEM_00021_member_lt_exterior hα htQ hout hx
  have htz := ratLT_add_left_local (sequenceValue_mem rationalScaleSequence_mem hv) he
    (ca.1 hya) hlt ht hz
  exact ratLE_lt_trans (ca.1 hx) htQ (funcFoundational_value_mem ratAddGraph_isFunc hz) hxt.1 htz

theorem seqD_mem_cauchySequences (em : ∀ p : Prop, p ∨ ¬p) {α : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) : seqD α ∈ cauchySequences := by
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  apply TA_PRO_00113_cauchy_equivalences.2.mpr
  have hseq := seqD_mem em hα
  refine ⟨hseq, ?_⟩
  intro e he hp
  obtain ⟨N, hN, ht⟩ := rationalScale_eventually_lt he hp
  refine ⟨N, hN, ?_⟩
  intro m n hm hn hNm hNn x y hx hy
  obtain ⟨a, ⟨_, va⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hm
  obtain ⟨b, ⟨_, vb⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hn
  have hxQ := sequenceValue_mem hseq hx
  have hyQ := sequenceValue_mem hseq hy
  obtain ⟨lo, hlo, hlo'⟩ := ratSub_exists hyQ he
  obtain ⟨hi, _, hhi⟩ := ratAdd_exists hyQ he
  obtain ⟨z, _, hz⟩ := ratAdd_exists hxQ he
  have hyz := member_lt_seqD_add hα (seqD_boundary hα hn vb hy).1 hm va hx he (ht m hm hNm a va) hz
  exact ⟨lo, hi, hlo', hhi, ratLT_add_cancel_right_local hlo hxQ he
    (ratSub_add_cancel hyQ he hlo') hz hyz,
    member_lt_seqD_add hα (seqD_boundary hα hm va hx).1 hn vb hy he (ht n hn hNn b vb) hhi⟩

/-- El mismo valor con codominio restringido a las sucesiones de Cauchy. -/
def seqDRestricted : ZFSet.{u} :=
  functionOfRelation dedekindCutsTA cauchySequences (fun α s => s = seqD α)

theorem seqDRestricted_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple dedekindCutsTA cauchySequences seqDRestricted.{u} :=
  ⟨_, rfl, mapGraph_isFunc (fun _ hα => seqD_mem_cauchySequences em hα)⟩

theorem seqDRestricted_value_iff (em : ∀ p : Prop, p ∨ ¬p) {α s : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) :
    FunctionValue dedekindCutsTA cauchySequences seqDRestricted α s ↔ s = seqD α := by
  unfold seqDRestricted
  rw [functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hα, h.symm ▸ seqD_mem_cauchySequences em hα, h⟩⟩

theorem seqDRestricted_iff_seqDFunction (em : ∀ p : Prop, p ∨ ¬p) {α s : ZFSet.{u}}
    (hα : α ∈ dedekindCutsTA) :
    FunctionValue dedekindCutsTA cauchySequences seqDRestricted α s ↔
      FunctionValue dedekindCutsTA rationalSequences seqDFunction α s :=
  (seqDRestricted_value_iff em hα).trans (seqDFunction_value_iff em hα).symm

end TratadoAnalisis.Comparison
