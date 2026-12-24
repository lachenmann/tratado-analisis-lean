import TratadoAnalisis.Chapter12.Traces

/-! §§12.4–5. El grafo del transporte exige literalmente el supremo de
la imagen de la traza. Su definición no depende de pruebas de completitud. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.Construction Dedekind.Definition
open Foundations.FunctionInverse Foundations.FunctionImage Foundations.FunctionComposition

noncomputable section

variable {E F : OrderedFieldData.{u}}

def traceImage (F : OrderedFieldData.{u}) (x : El E) :=
  functionImage rationalsTA F.S (rationalCopy F) (lowerTrace x)

theorem mem_traceImage {x : El E} {a : ZFSet.{u}} :
    a ∈ traceImage F x ↔ ∃ q : Q.{u}, j E q < x ∧ a = (j F q).val := by
  constructor
  · intro h
    obtain ⟨_, r, hr, hv⟩ := mem_functionImage_iff.mp h
    let q : Q := ⟨r, trace_sub x hr⟩
    exact ⟨q, (mem_trace q x).mp hr,
      functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (rational_isFunction F))
        q.mem hv (j_value F q)⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_functionImage_iff.mpr
      ⟨(j F q).mem, q.val, (mem_trace q x).mpr hq, j_value F q⟩

theorem traceImage_upper (x : El E) (q : Q.{u}) (h : x ≤ j E q) :
    IsUpperBound F.S (traceImage F x) F.ord (j F q).val := by
  refine ⟨(j F q).mem, ?_⟩
  intro a ha
  obtain ⟨r, hr, rfl⟩ := mem_traceImage.mp ha
  exact (j_le F r q).mp ((j_le E r q).mpr (le_trans hr.le h))

theorem traceImage_bounds (F : OrderedFieldData.{u}) (d : Dense E) (x : El E) :
    traceImage F x ⊆ F.S ∧ traceImage F x ≠ ∅ ∧
      ∃ b, IsUpperBound F.S (traceImage F x) F.ord b := by
  obtain ⟨q, hq⟩ := rational_below d x
  obtain ⟨r, hr⟩ := rational_above d x
  have h : (j F q).val ∈ traceImage F x := mem_traceImage.mpr ⟨q, hq, rfl⟩
  refine ⟨fun _ ha => (mem_functionImage_iff.mp ha).1,
    fun he => ZFSet.notMem_empty _ (he ▸ h), _, traceImage_upper x r hr.le⟩

def transport (E F : OrderedFieldData.{u}) :=
  functionOfRelation E.S F.S (fun a b => ∃ ha : a ∈ E.S,
    IsSupremum F.S (traceImage F (E := E) ⟨a, ha⟩) F.ord b)

theorem transport_value_iff (x : El E) (b : ZFSet.{u}) :
    FunctionValue E.S F.S (transport E F) x.val b ↔
      IsSupremum F.S (traceImage F x) F.ord b := by
  rw [transport, functionOfRelation_value_iff]
  exact ⟨fun h => h.2.2.elim (fun _ k => k), fun h => ⟨x.mem, h.1.1, x.mem, h⟩⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (e : Complete E) (f : Complete F)
include em e f

theorem transport_isFunction : IsFunctionTriple E.S F.S (transport E F) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro a ha
  let x : El E := ⟨a, ha⟩
  obtain ⟨hs, hn, hb⟩ := traceImage_bounds F (complete_dense em e) x
  obtain ⟨s, h⟩ := f.2 _ hs hn hb
  refine ⟨s, ⟨h.1.1, ha, h⟩, ?_⟩
  rintro t ⟨ht, _, k⟩
  exact F.laws.2.1.2.1 _ _ ht h.1.1 (k.2 _ h.1) (h.2 _ k.1)

def move (x : El E) : El F := readValue (transport_isFunction em e f) x.mem

theorem move_value (x : El E) :
    FunctionValue E.S F.S (transport E F) x.val (move em e f x).val :=
  read_spec (F := F) (transport_isFunction em e f) x.mem

theorem move_sup (x : El E) :
    IsSupremum F.S (traceImage F x) F.ord (move em e f x).val :=
  (transport_value_iff x _).mp (move_value em e f x)

/-- §12.4.5. Una cota racional en el origen da una cota en el destino.
En la otra dirección se intercala un racional antes de usar el supremo. -/
theorem move_trace (x : El E) : lowerTrace (move em e f x) = lowerTrace x := by
  apply trace_ext
  intro q
  have hs := move_sup em e f x
  constructor
  · intro h
    rcases em (x ≤ j E q) with k | k
    · have bound : move em e f x ≤ j F q := hs.2 _ (traceImage_upper x q k)
      exact (not_lt_of_ge bound h).elim
    exact not_le_lt _ _ k
  · intro h
    obtain ⟨r, hr, kr⟩ := complete_dense em e _ _ h
    have le : j F r ≤ move em e f x := hs.1.2 _ (mem_traceImage.mpr ⟨r, kr, rfl⟩)
    exact lt_of_lt_of_le ((j_lt F q r).mp ((j_lt E q r).mpr hr)) le

theorem move_le (x y : El E) : x ≤ y ↔ move em e f x ≤ move em e f y := by
  rw [trace_le em (complete_dense em e), trace_le em (complete_dense em f),
    move_trace, move_trace]

theorem move_lt (x y : El E) : x < y ↔ move em e f x < move em e f y :=
  reflect_lt (move_le em e f) x y

theorem move_injective : Function.Injective (move em e f) := fun _ _ => reflect_inj (move_le em e f)

theorem move_back (x : El E) : move em f e (move em e f x) = x := by
  apply trace_inj em (complete_dense em e)
  rw [move_trace, move_trace]

theorem transport_compose :
    composeTriple E.S F.S E.S (transport F E) (transport E F) = identityTriple E.S := by
  have h := transport_isFunction em e f
  have k := transport_isFunction em f e
  have hc := TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction h k)
  apply (function_eq_iff_values hc
    (TA_PRO_00014_mem_functionSpace_iff.mpr (identityTriple_isFunction E.S))).mpr
  intro a ha b c hb hc'
  obtain ⟨_, eq⟩ := identityTriple_value_iff.mp hc'
  subst c
  let x : El E := ⟨a, ha⟩
  have v := move_value em f e (move em e f x)
  rw [move_back] at v
  exact functionValue_unique hc ha hb ((composeTriple_value_iff ha k).mpr
    ⟨_, (move em e f x).mem, move_value em e f x, v⟩)

theorem transport_two_sided : IsTwoSidedInverse E.S F.S (transport E F) (transport F E) :=
  ⟨transport_isFunction em f e, transport_compose em e f, transport_compose em f e⟩

theorem transport_bijective : BijectiveTriple E.S F.S (transport E F) :=
  bijectiveTriple_of_inverse (transport_isFunction em e f) (transport_two_sided em e f)

theorem transport_inverse :
    inverseTriple E.S F.S (transport E F) (transport_bijective em e f) = transport F E :=
  twoSidedInverse_unique (transport_isFunction em e f)
    (inverseTriple_isTwoSided (transport_bijective em e f)) (transport_two_sided em e f)

theorem move_rational (q : Q.{u}) : move em e f (j E q) = j F q := by
  apply trace_inj em (complete_dense em f)
  rw [move_trace, trace_rational, trace_rational]

theorem transport_rational :
    composeTriple rationalsTA E.S F.S (transport E F) (rationalCopy E) = rationalCopy F := by
  have h := transport_isFunction em e f
  have hc := TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction (rational_isFunction E) h)
  have hf := TA_PRO_00014_mem_functionSpace_iff.mpr (rational_isFunction F)
  apply (function_eq_iff_values hc hf).mpr
  intro a ha b c hb hc'
  let q : Q := ⟨a, ha⟩
  have v := move_value em e f (j E q)
  rw [move_rational] at v
  exact (functionValue_unique hc ha hb ((composeTriple_value_iff ha h).mpr
    ⟨_, (j E q).mem, j_value E q, v⟩)).trans (functionValue_unique hf ha (j_value F q) hc')

end

end TratadoAnalisis.Chapter12
