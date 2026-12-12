import TratadoAnalisis.Cauchy.RationalApproximants

/-! §§10.2.8–9. Índices admisibles por separación en ω y triple del selector.
La longitud de la búsqueda del mínimo no es un dato efectivo del cociente. -/

namespace TratadoAnalisis.Cauchy.Chapter10Selector

universe u

open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Integers.Order Foundations.FunctionSpace Foundations.FunctionTriple
open Rationals.Construction Rationals.Additive Rationals.OrderDefinition Rationals.TotalOrder
open RationalConvergence RationalSequences

def admissibleIndices (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) :
    ZFSet.{u} :=
  ZFSet.sep (fun n => RatLT ratZero e ∧
    ∃ k : Nat, n = natEncode k ∧ RationalApproximationIndex x (rationalEmbedding e he) k)
    omegaTA

theorem mem_admissibleIndices_iff (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (k : Nat) :
    natEncode k ∈ admissibleIndices x he ↔
      RatLT ratZero e ∧ RationalApproximationIndex x (rationalEmbedding e he) k := by
  unfold admissibleIndices
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, hpos, j, hj, h⟩
    rw [natEncode_injective hj]
    exact ⟨hpos, h⟩
  · rintro ⟨hpos, h⟩
    exact ⟨natEncode_mem_omegaTA k, hpos, k, rfl, h⟩

def IsLeastAdmissible (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (n : ZFSet.{u}) : Prop :=
  n ∈ admissibleIndices x he ∧ ∀ m ∈ admissibleIndices x he, NatLETA n m

theorem isLeastAdmissible_unique {x : CauchyQuotient.{u}} {e n m : ZFSet.{u}}
    {he : e ∈ rationalsTA} (hn : IsLeastAdmissible x he n) (hm : IsLeastAdmissible x he m) :
    n = m :=
  natLE_antisymm_local (ZFSet.mem_sep.mp hn.1).1 (ZFSet.mem_sep.mp hm.1).1
    (hn.2 _ hm.1) (hm.2 _ hn.1)

def approximationFunction (em : ∀ p : Prop, p ∨ ¬p) : ZFSet.{u} :=
  functionTriple (cartesianProductFoundational cauchyQuotientTA rationalsTA)
    rationalsTA (rationalApproximationGraph em)

theorem approximationFunction_isFunction (em : ∀ p : Prop, p ∨ ¬p) :
    IsFunctionTriple (cartesianProductFoundational cauchyQuotientTA rationalsTA)
      rationalsTA (approximationFunction.{u} em) :=
  ⟨_, rfl, rationalApproximationGraph_isFunc em⟩

theorem approximationFunction_value_iff (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e q : ZFSet.{u}} (he : e ∈ rationalsTA) :
    FunctionValue (cartesianProductFoundational cauchyQuotientTA rationalsTA)
      rationalsTA (approximationFunction em) (ZFSet.pair x.val e) q ↔
        q = (rationalApproximation em x he).val :=
  (functionValue_iff_graph (G := rationalApproximationGraph em) rfl).trans
    (mem_rationalApproximationGraph_iff em x he)

theorem approximationFunction_of_nonpositive (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (hn : RatLE e ratZero) :
    FunctionValue (cartesianProductFoundational cauchyQuotientTA rationalsTA)
      rationalsTA (approximationFunction em) (ZFSet.pair x.val e) ratZero :=
  (approximationFunction_value_iff em x he).mpr
    (rationalApproximation_of_nonpositive em x he hn).symm

theorem approximationFunction_at_minimum (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃ n, IsLeastAdmissible x he n ∧
      ∃ q, SequenceValue rationalEnumerationSequence n q ∧
        FunctionValue (cartesianProductFoundational cauchyQuotientTA rationalsTA)
          rationalsTA (approximationFunction em) (ZFSet.pair x.val e) q := by
  obtain ⟨k, hk, heq⟩ := rationalApproximation_at_least_index em x he hpos
  refine ⟨natEncode k, ⟨(mem_admissibleIndices_iff x he k).mpr ⟨hpos, hk.1⟩, ?_⟩,
    rationalEnumeration k, (rationalEnumerationSequence_value_iff k).mpr rfl,
    (approximationFunction_value_iff em x he).mpr (congrArg Subtype.val heq.symm)⟩
  intro m hm
  obtain ⟨_, _, j, rfl, hj⟩ := ZFSet.mem_sep.mp hm
  exact (NatLETA_natEncode_iff k j).mpr (hk.2 j hj)

theorem leastAdmissible_exists_unique (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃! n, IsLeastAdmissible x he n := by
  obtain ⟨n, hn, _⟩ := approximationFunction_at_minimum em x he hpos
  exact ⟨n, hn, fun _ hm => isLeastAdmissible_unique hm hn⟩

theorem admissibleIndices_nonempty_iff (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) :
    (∃ n, n ∈ admissibleIndices x he) ↔ RatLT ratZero e := by
  constructor
  · rintro ⟨_, hn⟩
    exact (ZFSet.mem_sep.mp hn).2.1
  · intro hpos
    obtain ⟨n, hn, _⟩ := leastAdmissible_exists_unique em x he hpos
    exact ⟨n, hn.1⟩

end TratadoAnalisis.Cauchy.Chapter10Selector
