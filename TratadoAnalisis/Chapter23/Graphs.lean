import TratadoAnalisis.Chapter23.Core

/-! §23.1.1–4. Los términos y la evaluación constituyen triples de dominio exacto. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

def functionsOn (D : Set (El F)) := functionSpace (encode D) F.S

def familyTriple (s : FunSeq D) :=
  functionOfRelation omegaTA (functionsOn D)
    (fun i v => ∃ n, i = natEncode n ∧ v = funTriple (s n))

theorem family_mem (s : FunSeq D) :
    familyTriple s ∈ functionSpace omegaTA (functionsOn D) := by
  apply functionOfRelation_mem
  intro i hi
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
  refine ⟨_, ⟨TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function (s n)), n, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, m, h, rfl⟩
  rw [natEncode_injective h]

theorem family_term (s : FunSeq D) (n : Nat) :
    FunctionValue omegaTA (functionsOn D) (familyTriple s) (natEncode n) (funTriple (s n)) :=
  functionOfRelation_value_iff.mpr ⟨natEncode_mem_omegaTA n,
    TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function (s n)), n, rfl, rfl⟩

theorem evaluation_unique (s : FunSeq D) (x : Point D) :
    ∃! g, IsFunctionTriple omegaTA F.S g ∧
      ∀ n, FunctionValue omegaTA F.S g (natEncode n) (s n x).val :=
  ⟨_, ⟨graph_function (atPoint s x), term (atPoint s x)⟩,
    fun _ h => descend_unique (graph_function (atPoint s x)) h.1 h.2⟩

theorem pointwise_graph {s : FunSeq D} {f : RFun D} :
    Pointwise s f ↔ ∀ x, GraphTends (graph (atPoint s x)) (f x) :=
  forall_congr' fun _ => graph_tends_iff.symm

theorem limit_triple_unique (em : ∀ p : Prop, p ∨ ¬p) {s : FunSeq D} {f g : RFun D}
    (h : Pointwise s f) (k : Pointwise s g) : funTriple f = funTriple g :=
  congrArg funTriple (h.unique em k)

end

end TratadoAnalisis.Chapter23
