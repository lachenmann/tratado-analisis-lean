import TratadoAnalisis.Chapter15.Families
import TratadoAnalisis.Chapter15.Conditional
import TratadoAnalisis.Chapter15.Enumerated

/-! §15.8. Recorridos de sucesiones y familias numerables de partes codificadas en ω. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionImage
open Foundations.IndexedFamily Foundations.RelationalFunctions

theorem image_iff (a : RealSeq F) (x : El F) :
    x.val ∈ functionImage omegaTA F.S (graph a) omegaTA ↔ ∃ n, a n = x := by
  constructor
  · intro h
    obtain ⟨_, i, hi, t⟩ := mem_functionImage_iff.mp h
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
    exact ⟨n, El.ext (functionValue_unique (graph_mem a) hi (term a n) t)⟩
  · rintro ⟨n, rfl⟩
    exact mem_functionImage_iff.mpr ⟨(a n).mem, _, natEncode_mem_omegaTA n, term a n⟩

theorem enumeration_graph (a : RealSeq F) :
    Enumerates a A ↔ functionImage omegaTA F.S (graph a) omegaTA = encode A := by
  constructor
  · intro h
    apply ZFSet.ext
    intro v
    have both (hv : v ∈ F.S) : v ∈ functionImage omegaTA F.S (graph a) omegaTA ↔ v ∈ encode A :=
      (image_iff a ⟨v, hv⟩).trans ((h _).symm.trans mem_encode.symm)
    exact ⟨fun k => (both (mem_functionImage_iff.mp k).1).mp k,
      fun k => (both (encoded_sub A k)).mpr k⟩
  · intro h x
    rw [← image_iff, h, mem_encode]

theorem seq_image : x ∈ seqClosure A ↔ ∃ g, GraphTends g x ∧
    functionImage omegaTA F.S g omegaTA ⊆ encode A := by
  constructor
  · rintro ⟨a, k, t⟩
    refine ⟨graph a, graph_tends_iff.mpr t, fun v h => ?_⟩
    have hv := (mem_functionImage_iff.mp h).1
    obtain ⟨n, e⟩ := (image_iff a ⟨v, hv⟩).mp h
    exact (mem_encode (x := ⟨v, hv⟩)).mpr (e ▸ k n)
  · rintro ⟨g, t, h⟩
    apply seq_graph.mpr
    refine ⟨g, t.1, fun n => mem_encode.mp (h ?_), t⟩
    exact mem_functionImage_iff.mpr ⟨(evaluate t.1 n).mem, _, natEncode_mem_omegaTA n,
      read_spec (F := F) (TA_PRO_00014_mem_functionSpace_iff.mp t.1) _⟩

def omegaFamily (E : Nat → Set (El F)) :=
  functionOfRelation omegaTA (ZFSet.powerset F.S)
    (fun i s => ∃ n, natEncode n = i ∧ encode (E n) = s)

theorem omega_family (E : Nat → Set (El F)) :
    IsIndexedSetFamily omegaTA F.S (omegaFamily E) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro i hi
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
  refine ⟨encode (E n), ⟨encoded_part _, n, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, m, h, rfl⟩
  rw [natEncode_injective h]

theorem omega_value (E : Nat → Set (El F)) (n : Nat) :
    FunctionValue omegaTA (ZFSet.powerset F.S) (omegaFamily E) (natEncode n) (encode (E n)) :=
  functionOfRelation_value_iff.mpr ⟨natEncode_mem_omegaTA n, encoded_part _, n, rfl, rfl⟩

theorem omega_read (E : Nat → Set (El F)) (n : Nat) :
    partAt F (omega_family E) (natEncode_mem_omegaTA n) = E n :=
  encode_injective (part_eq (omega_family E) _ (omega_value E n))

/-- Formulación sobre triples funcionales de la hipótesis condicional de §15.8.9. -/
def GraphChoice (F : OrderedFieldData.{u}) :=
  ∀ g, IsIndexedSetFamily omegaTA F.S g →
    (∀ i ∈ omegaTA, ∀ s, FunctionValue omegaTA (ZFSet.powerset F.S) g i s → ∃ v, v ∈ s) →
    ∃ a ∈ sequences F, ∀ i ∈ omegaTA, ∀ s v,
      FunctionValue omegaTA (ZFSet.powerset F.S) g i s → FunctionValue omegaTA F.S a i v → v ∈ s

theorem countable_choice_iff (F : OrderedFieldData.{u}) : CountableChoice F ↔ GraphChoice F := by
  constructor
  · intro cc g hg h
    let E := fun n => partAt F hg (natEncode_mem_omegaTA n)
    have t (n : Nat) : (E n).Nonempty := by
      obtain ⟨v, a⟩ := h _ (natEncode_mem_omegaTA n) _ (part_value hg _)
      obtain ⟨x, b, _⟩ := (ZFSet.mem_sep.mp a).2
      exact ⟨x, b⟩
    obtain ⟨a, ha⟩ := cc E t
    refine ⟨_, graph_mem a, ?_⟩
    intro i hi s v hs hv
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
    rw [← part_eq hg hi hs, functionValue_unique (graph_mem a) hi hv (term a n)]
    exact mem_encode.mpr (ha n)
  · intro cc E h
    have t : ∀ i ∈ omegaTA, ∀ s, FunctionValue omegaTA (ZFSet.powerset F.S) (omegaFamily E) i s →
        ∃ v, v ∈ s := by
      intro i hi s hs
      obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
      obtain ⟨x, a⟩ := h n
      rw [← part_eq (omega_family E) hi hs, omega_read]
      exact ⟨x.val, mem_encode.mpr a⟩
    obtain ⟨g, hg, k⟩ := cc _ (omega_family E) t
    refine ⟨evaluate hg, fun n => mem_encode.mp
      (k _ (natEncode_mem_omegaTA n) _ _ (omega_value E n) ?_)⟩
    exact read_spec (F := F) (TA_PRO_00014_mem_functionSpace_iff.mp hg) _

end

end TratadoAnalisis.Chapter15
