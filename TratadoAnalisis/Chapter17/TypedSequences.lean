import TratadoAnalisis.Chapter17.Algebra
import TratadoAnalisis.Chapter17.Sequential

/-! §17.2. Sucesiones y sobreyecciones dadas como triples con codominio D. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionComposition Foundations.FunctionSpace Foundations.FunctionTriple
open Foundations.UnaryQuotient (SurjectiveTriple)

variable {f : RFun D} {p : Point D} {g : ZFSet.{u}}

/-- El codominio de la sucesión es la parte codificada. Se leen sus valores
por unicidad y se recupera el triple original por extensionalidad. -/
theorem sequence_from_triple (hg : IsFunctionTriple omegaTA (encode D) g) :
    ∃ s : RealSeq F, (∀ n, s n ∈ D) ∧ seqInto s D = g := by
  have t := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  let v (n : Nat) := uniqueOutput (encode D)
    (FunctionValue omegaTA (encode D) g (natEncode n))
  have spec (n : Nat) : v n ∈ encode D ∧
      FunctionValue omegaTA (encode D) g (natEncode n) (v n) :=
    output_spec (functionValue_exists_unique t (natEncode_mem_omegaTA n))
  let s : RealSeq F := fun n => ⟨v n, encoded_sub D (spec n).1⟩
  have hs (n : Nat) : s n ∈ D := (mem_encode (x := s n)).mp (spec n).1
  refine ⟨s, hs, ?_⟩
  have k := TA_PRO_00014_mem_functionSpace_iff.mpr (seqInto_function hs)
  apply (function_eq_iff_values k t).mpr
  intro i hi b c hb hc
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
  have h : FunctionValue omegaTA (encode D) (seqInto s D) (natEncode n) (s n).val :=
    intoPart_value n hi
  exact (functionValue_unique k hi hb h).trans (functionValue_unique t hi (spec n).2 hc)

theorem enumeration_from_triple (hg : SurjectiveTriple omegaTA (encode D) g) :
    ∃ s : RealSeq F, Enumerates s D ∧ seqInto s D = g := by
  obtain ⟨s, hs, rfl⟩ := sequence_from_triple hg.1
  refine ⟨s, fun x => ⟨?_, ?_⟩, rfl⟩
  · intro h
    obtain ⟨i, hi, k⟩ := hg.2 _ (mem_encode.mpr h)
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
    exact ⟨n, El.ext (functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hg.1)
      hi (intoPart_value n hi) k)⟩
  · rintro ⟨n, rfl⟩
    exact hs n

/-- La inclusión del dominio en el cuerpo permite expresar la convergencia
del argumento sin identificar dos triples de codominios diferentes. -/
theorem seqCont_typed : SeqContAt f p ↔ ∀ s, IsFunctionTriple omegaTA (encode D) s →
    GraphTends (composeTriple omegaTA (encode D) F.S (funTriple (inclusion D)) s) p.val →
    GraphTends (composeTriple omegaTA (encode D) F.S (funTriple f) s) (f p) := by
  constructor
  · intro h g hg
    obtain ⟨s, hs, rfl⟩ := sequence_from_triple hg
    rw [← mapSeq_triple (inclusion D) hs, ← mapSeq_triple f hs, graph_tends_iff, graph_tends_iff]
    exact h s hs
  · intro h s hs
    have k := h _ (seqInto_function hs)
    rw [← mapSeq_triple (inclusion D) hs, ← mapSeq_triple f hs, graph_tends_iff, graph_tends_iff] at k
    exact k

theorem continuity_from_surjection (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hg : SurjectiveTriple omegaTA (encode D) g) :
    ContAt f p ↔ ∀ s, IsFunctionTriple omegaTA (encode D) s →
      GraphTends (composeTriple omegaTA (encode D) F.S (funTriple (inclusion D)) s) p.val →
      GraphTends (composeTriple omegaTA (encode D) F.S (funTriple f) s) (f p) := by
  obtain ⟨_, e, _⟩ := enumeration_from_triple hg
  exact (enumerated_continuity em C e).trans seqCont_typed

end

end TratadoAnalisis.Chapter17
