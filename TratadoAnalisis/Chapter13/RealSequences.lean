import TratadoAnalisis.Chapter13.ExtremeLimits

/-! Interfaz del capítulo 13 sobre los triples originales de ω en F.
Se traducen los cuantificadores de umbral e índice en ambas direcciones. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition
open Integers.Order AbstractCompleteness.Manual0008

noncomputable section

variable {F : OrderedFieldData.{u}}


def GraphTends (g : ZFSet.{u}) (x : El F) : Prop :=
  g ∈ sequences F ∧ ∀ ε : El F, 0 < ε → ∃ N ∈ omegaTA, ∀ i, NatLETA N i →
    ∀ y : El F, FunctionValue omegaTA F.S g i y.val → mag (y - x) < ε

def GraphCauchy (F : OrderedFieldData.{u}) (g : ZFSet.{u}) : Prop :=
  g ∈ sequences F ∧ ∀ ε : El F, 0 < ε → ∃ N ∈ omegaTA, ∀ i j, NatLETA N i → NatLETA N j →
    ∀ y z : El F, FunctionValue omegaTA F.S g i y.val →
      FunctionValue omegaTA F.S g j z.val → mag (y - z) < ε

def GraphBounded (F : OrderedFieldData.{u}) (g : ZFSet.{u}) : Prop :=
  g ∈ sequences F ∧
    (∃ v, IsUpperBound F.S (functionImage omegaTA F.S g omegaTA) F.ord v) ∧
    (∃ v, IsLowerBound F.S (functionImage omegaTA F.S g omegaTA) F.ord v)

variable {g : ZFSet.{u}} {a : RealSeq F} {x : El F}

theorem term_after {N : Nat} {i : ZFSet.{u}} (h : NatLETA (natEncode N) i)
    (v : FunctionValue omegaTA F.S (graph a) i x.val) : ∃ n, N ≤ n ∧ x = a n := by
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem h.2.1
  exact ⟨n, (NatLETA_natEncode_iff _ _).mp h, El.ext
    (functionValue_unique (graph_mem a) h.2.1 v (term a n))⟩

theorem graph_tends_iff : GraphTends (graph a) x ↔ a ⟶ᵣ x := by
  constructor
  · rintro ⟨_, h⟩ ε e
    obtain ⟨v, hv, t⟩ := h ε e
    obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hv
    exact ⟨N, fun n hn => t _ ((NatLETA_natEncode_iff N n).mpr hn) _ (term a n)⟩
  · refine fun h => ⟨graph_mem a, fun ε e => ?_⟩
    obtain ⟨N, t⟩ := h ε e
    refine ⟨_, natEncode_mem_omegaTA N, fun i hi y hy => ?_⟩
    obtain ⟨n, hn, rfl⟩ := term_after hi hy
    exact t n hn

theorem graph_cauchy_iff : GraphCauchy F (graph a) ↔ IsCauchy a := by
  constructor
  · rintro ⟨_, h⟩ ε e
    obtain ⟨v, hv, t⟩ := h ε e
    obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hv
    exact ⟨N, fun m n hm hn => t _ _ ((NatLETA_natEncode_iff N m).mpr hm)
      ((NatLETA_natEncode_iff N n).mpr hn) _ _ (term a m) (term a n)⟩
  · refine fun h => ⟨graph_mem a, fun ε e => ?_⟩
    obtain ⟨N, t⟩ := h ε e
    refine ⟨_, natEncode_mem_omegaTA N, fun i j hi hj y z hy hz => ?_⟩
    obtain ⟨m, hm, rfl⟩ := term_after hi hy
    obtain ⟨n, hn, rfl⟩ := term_after hj hz
    exact t m n hm hn

theorem graph_bounded_iff : GraphBounded F (graph a) ↔ Bounded a :=
  ⟨fun h => ⟨upperBounded_iff.mpr h.2.1, lowerBounded_iff.mpr h.2.2⟩,
    fun h => ⟨graph_mem a, upperBounded_iff.mp h.1, lowerBounded_iff.mp h.2⟩⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem cauchy_criterion (g : ZFSet.{u}) :
    (∃ x : El F, GraphTends g x) ↔ GraphCauchy F g := by
  constructor
  · rintro ⟨x, h⟩
    have hg := h.1
    rw [← graph_evaluate hg, graph_tends_iff] at h
    rw [← graph_evaluate hg, graph_cauchy_iff]
    exact h.cauchy
  · intro h
    have hg := h.1
    rw [← graph_evaluate hg, graph_cauchy_iff] at h
    exact ⟨_, (graph_evaluate hg) ▸ graph_tends_iff.mpr (cauchy_limit em C h)⟩

theorem bolzano_triple (h : GraphBounded F g) :
    ∃ (φ : Selector.{u}) (x : El F),
      GraphTends (composeTriple omegaTA omegaTA F.S g φ.fn) x := by
  have hg := h.1
  rw [← graph_evaluate hg, graph_bounded_iff] at h
  obtain ⟨φ, x, t⟩ := bolzano_weierstrass em C h
  refine ⟨φ, x, ?_⟩
  rw [← graph_evaluate hg, ← graph_extract, graph_tends_iff]
  exact t

theorem graph_singleton_iff (h : GraphBounded F g) :
    (∃ x : El F, GraphTends g x) ↔ ∃ v : ZFSet.{u}, limitPoints (evaluate h.1) = {v} := by
  have k : Bounded (evaluate h.1) := graph_bounded_iff.mp (by rwa [graph_evaluate])
  rw [← (convergence_extremes em C k).2]
  apply exists_congr
  intro x
  exact (show GraphTends g x ↔ GraphTends (graph (evaluate h.1)) x by rw [graph_evaluate]).trans
    graph_tends_iff

end

end TratadoAnalisis.Chapter13
