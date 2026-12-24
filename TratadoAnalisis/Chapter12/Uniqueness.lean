import TratadoAnalisis.Chapter12.TraceArithmetic
import TratadoAnalisis.Comparison.Isomorphism

/-! §§12.6.8–12.7.2. La única interfaz de comparación que se usa aquí es
el predicado de isomorfismo de §11.9.1. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.Construction Dedekind.Definition
open Foundations.FunctionInverse Foundations.FunctionImage Foundations.FunctionComposition

open Comparison (IsOrderedFieldIsomorphismTriple)
noncomputable section

variable {E F : OrderedFieldData.{u}} {ι κ g : ZFSet.{u}}

abbrev IsoOver (E F : OrderedFieldData.{u}) (ι κ g : ZFSet.{u}) : Prop :=
  IsOrderedFieldIsomorphismTriple E.S F.S E.z E.o F.z F.o
    E.plus E.times F.plus F.times E.ord F.ord g ∧
  composeTriple rationalsTA E.S F.S g ι = κ

/-- §12.7.1. Sólo se exige la equivalencia estricta y la conmutatividad.
No hay hipótesis de completitud, de densidad ni de aritmética en g. -/
theorem ordered_map_trace (hg : IsFunctionTriple E.S F.S g)
    (ho : ∀ ⦃a b c d⦄, FunctionValue E.S F.S g a c → FunctionValue E.S F.S g b d →
      (StrictFromLeManual E.ord a b ↔ StrictFromLeManual F.ord c d))
    (hfix : composeTriple rationalsTA E.S F.S g (rationalCopy E) = rationalCopy F)
    {x : El E} {y : El F} (v : FunctionValue E.S F.S g x.val y.val) :
    lowerTrace y = lowerTrace x := by
  apply trace_ext
  intro q
  have hv := j_value F q
  rw [← hfix] at hv
  obtain ⟨a, _, ha, ka⟩ := (composeTriple_value_iff q.mem hg).mp hv
  have he := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (rational_isFunction E))
    q.mem ha (j_value E q)
  subst a
  exact (ho ka v).symm

theorem embedding_strict (hg : Emb E F g) {a b c d : ZFSet.{u}}
    (hc : FunctionValue E.S F.S g a c) (hd : FunctionValue E.S F.S g b d) :
    StrictFromLeManual E.ord a b ↔ StrictFromLeManual F.ord c d := by
  have h := hg.2.2.2.2.2.2.2 hc hd
  refine ⟨fun k => ⟨h.mp k.1, ?_⟩, fun k => ⟨h.mpr k.1, ?_⟩⟩
  · rintro rfl
    exact k.2 (hg.2.2.1.2 hc hd)
  · rintro rfl
    exact k.2 (functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hg.2.2.1.1)
      (value_domain hg.2.2.1.1 hc) hc hd)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem transport_isomorphism (e : Complete E) (f : Complete F) :
    IsOrderedFieldIsomorphismTriple E.S F.S E.z E.o F.z F.o
      E.plus E.times F.plus F.times E.ord F.ord (transport E F) :=
  ⟨transport_embedding em e f, transport_bijective em e f⟩

theorem transport_over (e : Completion E ι) (f : Completion F κ) :
    IsoOver E F ι κ (transport E F) := by
  refine ⟨transport_isomorphism em e.1 f.1, ?_⟩
  rw [(completion_canonical e).1, (completion_canonical f).1]
  exact transport_rational em e.1 f.1

/-- La unicidad vale incluso para una incrustación que conmute con las copias. -/
theorem embedding_eq_transport (e : Completion E ι) (f : Completion F κ)
    (hg : Emb E F g) (hc : composeTriple rationalsTA E.S F.S g ι = κ) :
    g = transport E F := by
  rw [(completion_canonical e).1, (completion_canonical f).1] at hc
  have ht := TA_PRO_00014_mem_functionSpace_iff.mpr (transport_isFunction em e.1 f.1)
  have hm := TA_PRO_00014_mem_functionSpace_iff.mpr hg.2.2.1.1
  apply (function_eq_iff_values hm ht).mpr
  intro a ha y z hy hz
  let x : El E := ⟨a, ha⟩
  let v : El F := ⟨y, functionValue_mem hm hy⟩
  have k : lowerTrace v = lowerTrace x :=
    ordered_map_trace (x := x) (y := v) hg.2.2.1.1
      (fun _ _ _ _ => embedding_strict hg) hc hy
  have eq : v = move em e.1 f.1 x :=
    trace_inj em (complete_dense em f.1) (k.trans (move_trace em e.1 f.1 x).symm)
  exact (congrArg El.val eq).trans (functionValue_unique ht ha (move_value em e.1 f.1 x) hz)

theorem isomorphism_iff_transport (e : Completion E ι) (f : Completion F κ) :
    IsoOver E F ι κ g ↔ g = transport E F :=
  ⟨fun h => embedding_eq_transport em e f h.1.1 h.2, fun h => h.symm ▸ transport_over em e f⟩

theorem unique_isomorphism (e : Completion E ι) (f : Completion F κ) :
    ∃! t, IsoOver E F ι κ t :=
  ⟨transport E F, transport_over em e f,
    fun _ h => (isomorphism_iff_transport em e f).mp h⟩

/-- §12.7.2 en la firma original del capítulo 4, sin requerir un paquete auxiliar. -/
theorem unique_completion_isomorphism
    {A B zA oA zB oB : ZFSet.{u}}
    {addA mulA addB mulB : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {leA leB : ZFSet.{u} → ZFSet.{u} → Prop}
    (hA : IsRationalOrderedCompletion A zA oA addA mulA leA ι)
    (hB : IsRationalOrderedCompletion B zB oB addB mulB leB κ) :
    ∃! t : ZFSet.{u},
      IsOrderedFieldIsomorphismTriple A B zA oA zB oB addA mulA addB mulB leA leB t ∧
      composeTriple rationalsTA A B t ι = κ :=
  unique_isomorphism em (E := ⟨A, zA, oA, addA, mulA, leA, hA.1.1⟩)
    (F := ⟨B, zB, oB, addB, mulB, leB, hB.1.1⟩) hA hB

end

end TratadoAnalisis.Chapter12
