import TratadoAnalisis.Chapter16.Graphs
import TratadoAnalisis.Chapter16.Sequential

/-! §16.2. La sucesión de imágenes es la composición de los triples sobre ω y el dominio. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionComposition Foundations.FunctionSpace Foundations.FunctionTriple
open Foundations.FunctionImage

variable {f : RFun D} {s : RealSeq F}

def seqInto (s : RealSeq F) (D : Set (El F)) := intoPart omegaTA natEncode s D

theorem seqInto_function (hs : ∀ n, s n ∈ D) :
    IsFunctionTriple omegaTA (encode D) (seqInto s D) :=
  intoPart_function (graph_function _) hs

theorem mapSeq_triple (f : RFun D) (hs : ∀ n, s n ∈ D) :
    graph (mapSeq f s hs) =
      composeTriple omegaTA (encode D) F.S (funTriple f) (seqInto s D) := by
  symm
  apply descend_unique (graph_function _)
    (composeTriple_isFunction (seqInto_function hs) (funTriple_function f))
  intro n
  exact (composeTriple_value_iff (natEncode_mem_omegaTA n) (funTriple_function f)).mpr
    ⟨_, mem_encode.mpr (hs n), intoPart_value n (natEncode_mem_omegaTA n),
      funTriple_value f ⟨_, hs n⟩⟩

theorem admissible_graph :
    Admissible D a s ↔
      functionImage omegaTA F.S (graph s) omegaTA ⊆ encode (D \ {a}) ∧ GraphTends (graph s) a := by
  rw [graph_tends_iff]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨?_, k⟩
    intro v hv
    have t := (mem_functionImage_iff.mp hv).1
    obtain ⟨n, e⟩ := (image_iff s ⟨v, t⟩).mp hv
    exact (mem_encode (x := ⟨v, t⟩)).mpr (e ▸ h n)
  · rintro ⟨h, k⟩
    exact ⟨fun n => mem_encode.mp (h ((image_iff s (s n)).mpr ⟨n, rfl⟩)), k⟩

theorem sequential_graph :
    SequentialLimit f a L ↔ ∀ g, ∀ hg : g ∈ sequences F,
      functionImage omegaTA F.S g omegaTA ⊆ encode (D \ {a}) → GraphTends g a →
      GraphTends (composeTriple omegaTA (encode D) F.S (funTriple f) (seqInto (evaluate hg) D)) L := by
  constructor
  · intro h g hg m t
    have k : Admissible D a (evaluate hg) := by
      rw [admissible_graph, graph_evaluate]
      exact ⟨m, t⟩
    rw [← mapSeq_triple f k.inDomain, graph_tends_iff]
    exact h _ k
  · intro h s hs
    obtain ⟨m, t⟩ := admissible_graph.mp hs
    have k := h _ (graph_mem s) m t
    rw [evaluate_graph, ← mapSeq_triple f hs.inDomain, graph_tends_iff] at k
    exact k

end

end TratadoAnalisis.Chapter16
