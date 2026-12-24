import TratadoAnalisis.Chapter12.RationalUniqueness

/-! §§12.4.1–3 y 12.5.1. Trazas como subconjuntos del portador racional.
La definición es total incluso sin la hipótesis arquimediana. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.Construction Dedekind.Definition
open Foundations.FunctionInverse Foundations.FunctionImage Foundations.FunctionComposition

noncomputable section

variable {E F : OrderedFieldData.{u}} {x y : El E} {r : ZFSet.{u}}

def lowerTrace (x : El E) : ZFSet.{u} :=
  ZFSet.sep (fun q => ∃ h : q ∈ rationalsTA, j E ⟨q, h⟩ < x) rationalsTA

theorem trace_sub (x : El E) : lowerTrace x ⊆ rationalsTA :=
  fun _ h => (ZFSet.mem_sep.mp h).1

theorem mem_trace (q : Q.{u}) (x : El E) : q.val ∈ lowerTrace x ↔ j E q < x :=
  ⟨fun h => (ZFSet.mem_sep.mp h).2.elim (fun _ k => k),
    fun h => ZFSet.mem_sep.mpr ⟨q.mem, q.mem, h⟩⟩

theorem trace_ext {y : El F} (h : ∀ q : Q.{u}, j E q < x ↔ j F q < y) :
    lowerTrace x = lowerTrace y := by
  apply ZFSet.ext
  intro r
  have both (hr : r ∈ rationalsTA) : r ∈ lowerTrace x ↔ r ∈ lowerTrace y :=
    (mem_trace ⟨r, hr⟩ x).trans ((h ⟨r, hr⟩).trans (mem_trace ⟨r, hr⟩ y).symm)
  exact ⟨fun k => (both (trace_sub x k)).mp k, fun k => (both (trace_sub y k)).mpr k⟩

def traceFunction (E : OrderedFieldData.{u}) :=
  functionOfRelation E.S (ZFSet.powerset rationalsTA) (fun a b =>
    ∃ ha : a ∈ E.S, b = lowerTrace (E := E) ⟨a, ha⟩)

theorem traceFunction_isFunction (E : OrderedFieldData.{u}) :
    IsFunctionTriple E.S (ZFSet.powerset rationalsTA) (traceFunction E) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro a ha
  let t : El E := ⟨a, ha⟩
  exact ⟨lowerTrace t, ⟨ZFSet.mem_powerset.mpr (trace_sub t), ha, rfl⟩,
    fun _ h => h.2.elim (fun _ e => e)⟩

theorem traceFunction_value (x : El E) :
    FunctionValue E.S (ZFSet.powerset rationalsTA) (traceFunction E) x.val (lowerTrace x) :=
  functionOfRelation_value_iff.mpr
    ⟨x.mem, ZFSet.mem_powerset.mpr (trace_sub x), x.mem, rfl⟩

theorem rational_below (d : Dense E) (x : El E) : ∃ q, j E q < x := by
  have h := (translate_lt 0 1 (x - 1)).mpr (pos_one E)
  rw [plus_comm 0, plus_zero, plus_comm 1, minus_plus] at h
  obtain ⟨q, _, k⟩ := d _ _ h
  exact ⟨q, k⟩

theorem rational_above (d : Dense E) (x : El E) : ∃ q, x < j E q := by
  have h := (translate_lt 0 1 x).mpr (pos_one E)
  rw [plus_comm 0, plus_zero] at h
  obtain ⟨q, k, _⟩ := d _ _ h
  exact ⟨q, k⟩

theorem trace_cut (d : Dense E) (x : El E) : lowerTrace x ∈ dedekindCutsTA := by
  apply TA_PRO_00079_mem_dedekindCuts_iff.mpr
  refine ⟨trace_sub x, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := rational_below d x
    intro he
    exact ZFSet.notMem_empty q.val (he ▸ (mem_trace q x).mpr hq)
  · obtain ⟨q, hq⟩ := rational_above d x
    intro he
    exact (not_lt_of_ge hq.le) ((mem_trace q x).mp (he.symm ▸ q.mem))
  · intro a ha b hb lt
    let p : Q := ⟨a, trace_sub x ha⟩
    let q : Q := ⟨b, hb⟩
    exact (mem_trace q x).mpr (lt_trans ((j_lt E q p).mp lt) ((mem_trace p x).mp ha))
  · intro a ha
    let p : Q := ⟨a, trace_sub x ha⟩
    obtain ⟨q, h, k⟩ := d _ _ ((mem_trace p x).mp ha)
    exact ⟨q.val, (mem_trace q x).mpr k, (j_lt E p q).mpr h⟩

theorem trace_rational (E : OrderedFieldData.{u}) (q : Q.{u}) :
    lowerTrace (j E q) = rationalSection q.val := by
  apply ZFSet.ext
  intro a
  rw [TA_DEF_00081_mem_rationalSection_iff]
  constructor
  · intro h
    let r : Q := ⟨a, trace_sub _ h⟩
    exact ⟨r.mem, (j_lt E r q).mpr ((mem_trace r _).mp h)⟩
  · rintro ⟨hr, lt⟩
    exact (mem_trace ⟨a, hr⟩ _).mpr ((j_lt E ⟨a, hr⟩ q).mp lt)

theorem trace_mono (h : x ≤ y) : lowerTrace x ⊆ lowerTrace y := by
  intro a ha
  let q : Q := ⟨a, trace_sub _ ha⟩
  exact (mem_trace q y).mpr (lt_of_lt_of_le ((mem_trace q x).mp ha) h)

theorem not_le_lt (a b : El E) (h : ¬ a ≤ b) : b < a :=
  lt_iff_le_not_ge.mpr ⟨(comparable b a).resolve_right h, h⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem trace_le (d : Dense E) (x y : El E) : x ≤ y ↔ lowerTrace x ⊆ lowerTrace y := by
  refine ⟨trace_mono, fun h => ?_⟩
  rcases em (x ≤ y) with a | a
  · exact a
  obtain ⟨q, hq, kq⟩ := d _ _ (not_le_lt x y a)
  exact (not_lt_of_ge hq.le ((mem_trace q y).mp (h ((mem_trace q x).mpr kq)))).elim

theorem trace_lt (d : Dense E) (x y : El E) :
    x < y ↔ lowerTrace x ⊆ lowerTrace y ∧ ¬ lowerTrace y ⊆ lowerTrace x := by
  rw [lt_iff_le_not_ge, trace_le em d x y, trace_le em d y x]

theorem trace_inj (d : Dense E) (h : lowerTrace x = lowerTrace y) : x = y :=
  le_antisymm ((trace_le em d x y).mpr (fun _ ha => h ▸ ha))
    ((trace_le em d y x).mpr (fun _ ha => h.symm ▸ ha))

theorem arch_trace_cut (h : Arch E) (x : El E) : lowerTrace x ∈ dedekindCutsTA :=
  trace_cut (arch_dense em h) x

end

end TratadoAnalisis.Chapter12
