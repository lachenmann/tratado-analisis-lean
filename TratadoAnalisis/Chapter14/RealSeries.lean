import TratadoAnalisis.Chapter14.Boundary
import TratadoAnalisis.Chapter14.Condensation
import TratadoAnalisis.Chapter14.Permutations
import TratadoAnalisis.Chapter14.Remainders
import TratadoAnalisis.Chapter14.RootMap
import TratadoAnalisis.Chapter14.Shuffle

/-! Capítulo 14. Series numéricas y suma definida sobre su dominio de convergencia. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage AbstractCompleteness.Manual0008 Naturals.Foundational

variable {g : ZFSet.{u}}

theorem partial_sums_function (F : OrderedFieldData.{u}) :
    IsFunctionTriple (sequences F) (sequences F) (onSequences (@sums F)) :=
  operator_function _

theorem partial_sums_value (h : g ∈ sequences F) :
    FunctionValue (sequences F) (sequences F) (onSequences (@sums F)) g
      (graph (sums (evaluate h))) := by
  have v := operator_value sums (evaluate (F := F) h)
  rwa [graph_evaluate] at v

def sumMap (F : OrderedFieldData.{u}) :=
  functionOfRelation (convergentSeries F) F.S (fun g v =>
    ∃ (a : RealSeq F) (x : El F), g = graph a ∧ v = x.val ∧ SumsTo a x)

def absoluteSeries (F : OrderedFieldData.{u}) :=
  ZFSet.sep (fun g => ∃ a : RealSeq F, g = graph a ∧ Absolute a) (sequences F)

def conditionalSeries (F : OrderedFieldData.{u}) :=
  ZFSet.sep (fun g => g ∉ absoluteSeries F) (convergentSeries F)

theorem mem_absolute : graph a ∈ absoluteSeries F ↔ Absolute a := by
  refine ⟨fun h => ?_, fun h => ZFSet.mem_sep.mpr ⟨graph_mem a, a, rfl, h⟩⟩
  obtain ⟨b, e, hb⟩ := (ZFSet.mem_sep.mp h).2
  exact graph_injective e ▸ hb

theorem mem_conditional : graph a ∈ conditionalSeries F ↔ Conditional a := by
  rw [conditionalSeries, ZFSet.mem_sep, mem_convergent, mem_absolute]
  rfl

theorem sum_value :
    FunctionValue (convergentSeries F) F.S (sumMap F) (graph a) x.val ↔ SumsTo a x := by
  rw [sumMap, functionOfRelation_value_iff]
  refine ⟨?_, fun t => ⟨mem_convergent.mpr ⟨_,t⟩, x.mem, a, x, rfl, rfl, t⟩⟩
  rintro ⟨_, _, b, y, e, v, t⟩
  rw [graph_injective e, El.ext v]
  exact t

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em in
theorem sum_function (F : OrderedFieldData.{u}) :
    IsFunctionTriple (convergentSeries F) F.S (sumMap F) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro g hg
  obtain ⟨a, rfl, x, h⟩ := (ZFSet.mem_sep.mp hg).2
  refine ⟨x.val, ⟨x.mem, a, x, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨_, b, y, e, rfl, k⟩
  obtain rfl := graph_injective e
  exact congrArg El.val (limit_unique em k h)

include em C in
theorem absolute_proper :
    absoluteSeries F ⊆ convergentSeries F ∧ absoluteSeries F ≠ convergentSeries F ∧
    conditionalSeries F ≠ ∅ := by
  have c := (paired_conditional em C).2
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, rfl, h⟩ := (ZFSet.mem_sep.mp hg).2
    exact mem_convergent.mpr (absolute_summable em C h)
  · intro e
    have h := mem_convergent.mpr c.1
    rw [← e] at h
    exact c.2 (mem_absolute.mp h)
  · intro e
    exact ZFSet.notMem_empty _ (e ▸ mem_conditional.mpr c)

include em C in
theorem graph_series_cauchy (h : g ∈ sequences F) :
    g ∈ convergentSeries F ↔ GraphCauchy F (graph (sums (evaluate h))) := by
  have v := mem_convergent (a := evaluate (F := F) h)
  rw [graph_evaluate] at v
  rw [v, graph_cauchy_iff]
  exact cauchy_iff em C

include em C in
theorem sum_supremum (h : Nonneg a) (s : Summable a) :
    IsSupremum F.S (functionImage omegaTA F.S (graph (sums a)) omegaTA) F.ord (total em s).val := by
  have u := (nonneg_iff em C h).mp s
  rw [range_eq, (total_iff em s).mpr (nonneg_sum em C h u)]
  exact upper_spec C u 0

include em C in
theorem absolute_rearrangement {f : Nat → Nat} (p : Function.Bijective f) (h : Absolute a) :
    ∃ (s : Summable a) (r : Summable (reorder a f)) (t : Absolute (reorder a f)),
      total em r = total em s ∧ total em t = total em h := by
  have s := absolute_summable em C h
  obtain ⟨u, v⟩ := rearrangement p (sums_total em s) (sums_total em h)
  exact ⟨s, ⟨_,u⟩, ⟨_,v⟩, (total_iff em _).mpr u, (total_iff em _).mpr v⟩

end

end TratadoAnalisis.Chapter14
