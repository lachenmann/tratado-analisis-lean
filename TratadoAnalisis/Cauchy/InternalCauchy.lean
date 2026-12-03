import TratadoAnalisis.Cauchy.OrderedField
import TratadoAnalisis.Foundations.FunctionSpace

/-!
# Sucesiones de Cauchy en el cuerpo de Cauchy (§10.1)

La evaluación y la condición de Cauchy se expresan en el cociente.
El criterio racional usa una tolerancia positiva menor que la dada.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Foundations.FunctionSpace Foundations.FunctionTriple
open Naturals.Foundational Naturals.Recursion Integers.Order
open RationalSequences SequenceOperations RationalConvergence
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.OrderDefinition
open Rationals.DifferenceOrder Rationals.TotalOrder

/-- Conjunto de funciones de los naturales en el cuerpo de Cauchy. -/
def cauchyRealSequences : ZFSet.{u} :=
  functionSpace omegaTA cauchyQuotientTA

theorem mem_cauchyRealSequences_iff {s : ZFSet.{u}} :
    s ∈ cauchyRealSequences ↔ IsFunctionTriple omegaTA cauchyQuotientTA s :=
  TA_PRO_00014_mem_functionSpace_iff

/-- Evaluación relacional de una sucesión de clases. -/
abbrev CauchyRealSequenceValue (s n x : ZFSet.{u}) : Prop :=
  FunctionValue omegaTA cauchyQuotientTA s n x

theorem cauchyRealSequenceValue_mem {s n x : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (hx : CauchyRealSequenceValue s n x) :
    x ∈ cauchyQuotientTA :=
  functionValue_mem hs hx

theorem cauchyRealSequenceValue_exists_unique {s n : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (hn : n ∈ omegaTA) :
    ∃! x : ZFSet.{u}, x ∈ cauchyQuotientTA ∧ CauchyRealSequenceValue s n x :=
  functionValue_exists_unique hs hn

theorem cauchyRealSequenceValue_unique {s n x y : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (hn : n ∈ omegaTA)
    (hx : CauchyRealSequenceValue s n x) (hy : CauchyRealSequenceValue s n y) : x = y :=
  functionValue_unique hs hn hx hy

namespace CauchyQuotient

/-- El máximo de una clase y su opuesto, en la interfaz tipada del cociente. -/
def IsAbsoluteValue (x a : CauchyQuotient.{u}) : Prop :=
  (a = x ∨ a = x.neg) ∧ x.le a ∧ x.neg.le a

theorem absoluteValue_exists_unique (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u}) :
    ∃! a : CauchyQuotient.{u}, IsAbsoluteValue x a := by
  have unique {a b : CauchyQuotient.{u}} (ha : IsAbsoluteValue x a)
      (hb : IsAbsoluteValue x b) : a.le b := by
    rcases ha.1 with rfl | rfl
    · exact hb.2.1
    · exact hb.2.2
  have witness {a : CauchyQuotient.{u}} (ha : IsAbsoluteValue x a) :
      ∃! b : CauchyQuotient.{u}, IsAbsoluteValue x b :=
    ⟨a, ha, fun _ hb => le_antisymm (unique hb ha) (unique ha hb)⟩
  rcases le_total em x x.neg with h | h
  · exact witness ⟨Or.inr rfl, h, le_refl _⟩
  · exact witness ⟨Or.inl rfl, le_refl _, h⟩

private theorem lt_trans {x y z : CauchyQuotient.{u}} (hxy : x.lt y) (hyz : y.lt z) :
    x.lt z := by
  refine ⟨le_trans hxy.1 hyz.1, ?_⟩
  intro hxz
  exact hxy.2 (le_antisymm hxy.1 (hxz.symm ▸ hyz.1))

end CauchyQuotient

/-- Todo par de valores en la cola desde N difiere en menos que la tolerancia. -/
def CauchyRealTailWithin (s N : ZFSet.{u}) (e : CauchyQuotient.{u}) : Prop :=
  ∀ m n : ZFSet.{u}, m ∈ omegaTA → n ∈ omegaTA → NatLETA N m → NatLETA N n →
    ∀ x y : CauchyQuotient.{u},
      CauchyRealSequenceValue s m x.val → CauchyRealSequenceValue s n y.val →
      ∃ a : CauchyQuotient.{u}, (x.sub y).IsAbsoluteValue a ∧ a.lt e

/-- Condición de Cauchy con tolerancias del propio cuerpo (§10.1.1). -/
def IsCauchyInQuotient (s : ZFSet.{u}) : Prop :=
  s ∈ cauchyRealSequences ∧
    ∀ e : CauchyQuotient.{u}, CauchyQuotient.zero.lt e →
      ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ CauchyRealTailWithin s N e

private theorem positive_rationalEmbedding (em : ∀ p : Prop, p ∨ ¬p)
    {q : ZFSet.{u}} (hq : q ∈ rationalsTA) (h0q : RatLT ratZero q) :
    CauchyQuotient.zero.lt (rationalEmbedding q hq) := by
  have h := (rationalEmbedding_lt_iff em ratZero q ratZero_mem_rationalsTA hq).mp h0q
  rwa [rationalEmbedding_zero] at h

/-- Toda escala positiva contiene una escala racional positiva (§10.1.2). -/
theorem rational_positive_scale_below (em : ∀ p : Prop, p ∨ ¬p)
    (e : CauchyQuotient.{u}) (h0e : CauchyQuotient.zero.lt e) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RatLT ratZero q ∧
      CauchyQuotient.zero.lt (rationalEmbedding q hq) ∧ (rationalEmbedding q hq).lt e := by
  obtain ⟨a, rfl⟩ := CauchyQuotient.ofSequence_surjective e
  have hmargin := (CauchyQuotient.ofSequence_lt_iff_eventualStrictMargin em).mp h0e
  obtain ⟨d, hd, h0d, N, hN, htail⟩ := hmargin
  obtain ⟨q, hq, h0q, hdouble⟩ := positive_half hd h0d
  refine ⟨q, hq, h0q, positive_rationalEmbedding em hq h0q, ?_⟩
  apply CauchyQuotient.ofSequence_lt_of_eventualStrictMargin
  refine ⟨q, hq, h0q, N, hN, ?_⟩
  intro n hn hNn x y s hx hy hs
  have ex := (constantSequence_value_iff hq hn).mp hx
  subst x
  have es := RatAdd_unique hq hq hs hdouble
  rw [es]
  exact htail n hn hNn ratZero y d
    ((constantSequence_value_iff ratZero_mem_rationalsTA hn).mpr rfl) hy (zero_add_rel hd)

/-- Basta comprobar la condición de Cauchy en las escalas racionales positivas (§10.1.3). -/
theorem isCauchyInQuotient_iff_rational (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} :
    IsCauchyInQuotient s ↔
      s ∈ cauchyRealSequences ∧
      ∀ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RatLT ratZero q →
        ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ CauchyRealTailWithin s N (rationalEmbedding q hq) := by
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨hs, fun q hq hpos => ht (rationalEmbedding q hq) (positive_rationalEmbedding em hq hpos)⟩
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    intro e he
    obtain ⟨q, hq, hpos, _, hqe⟩ := rational_positive_scale_below em e he
    obtain ⟨N, hN, htail⟩ := ht q hq hpos
    refine ⟨N, hN, ?_⟩
    intro m n hm hn hNm hNn x y hx hy
    obtain ⟨a, ha, haq⟩ := htail m n hm hn hNm hNn x y hx hy
    exact ⟨a, ha, CauchyQuotient.lt_trans haq hqe⟩

end TratadoAnalisis.Cauchy
