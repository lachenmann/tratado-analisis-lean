import TratadoAnalisis.Chapter15.Adjacent
import TratadoAnalisis.Chapter15.Irrationals
import TratadoAnalisis.Chapter15.SequenceGraphs

/-! Capítulo 15. Topología de la recta real sobre el portador conjuntista de §12.9. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple

def PartOperator (T : Set (El F) → Set (El F)) :=
  IsFunctionTriple (ZFSet.powerset F.S) (ZFSet.powerset F.S) (onParts T) ∧
  ∀ A, FunctionValue (ZFSet.powerset F.S) (ZFSet.powerset F.S) (onParts T)
    (encode A) (encode (T A))

theorem topology_operators (F : OrderedFieldData.{u}) :
    PartOperator (@interior F) ∧ PartOperator (@exterior F) ∧ PartOperator (@closure F) ∧
    PartOperator (@derived F) ∧ PartOperator (@frontier F) ∧ PartOperator (@seqClosure F) := by
  have op (T : Set (El F) → Set (El F)) : PartOperator T := ⟨parts_function T, parts_apply T⟩
  exact ⟨op _, op _, op _, op _, op _, op _⟩

theorem encoded_ball (r : Rad F) : y.val ∈ encode (ball x r) ↔ mag (y-x) < r.val :=
  mem_encode

theorem encoded_interior {s : ZFSet.{u}} :
    x.val ∈ encode (interior (decode F s)) ↔ ∃ r : Rad F, encode (ball x r) ⊆ s := by
  rw [mem_encode]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun _ h => ?_⟩
    obtain ⟨y, a, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact hr a
  · rintro ⟨r, hr⟩
    exact ⟨r, fun _ h => hr (mem_encode.mpr h)⟩

theorem encoded_seq {s : ZFSet.{u}} (k : s ⊆ F.S) :
    x.val ∈ encode (seqClosure (decode F s)) ↔
      ∃ g, GraphTends g x ∧ Foundations.FunctionImage.functionImage
        Naturals.Foundational.omegaTA F.S g Naturals.Foundational.omegaTA ⊆ s := by
  rw [mem_encode, seq_image, encode_decode k]

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem adherent_iff_inter : x ∈ closure A ↔ ∀ r : Rad F, ball x r ∩ A ≠ ∅ := by
  rw [closure_iff em, exterior_iff]
  exact ⟨fun h r t => h ⟨r, t⟩, fun h k => k.elim h⟩

theorem acc_iff_inter : x ∈ derived A ↔ ∀ r : Rad F, (ball x r \ {x}) ∩ A ≠ ∅ := by
  rw [acc_iff]
  constructor
  · intro h r a
    obtain ⟨y, b, t, k⟩ := h r
    exact disjoint_iff.mp a y ⟨k, t⟩ b
  · intro h r
    apply recover_prop em
    exact fun k => h r (disjoint_iff.mpr fun y b a => k ⟨y, a, b.2, b.1⟩)

theorem frontier_iff_inter : x ∈ frontier A ↔ ∀ r : Rad F,
    ball x r ∩ A ≠ ∅ ∧ ball x r ∩ Aᶜ ≠ ∅ :=
  ⟨fun h r => ⟨(adherent_iff_inter em).mp h.1 r, (adherent_iff_inter em).mp h.2 r⟩,
    fun h => ⟨(adherent_iff_inter em).mpr fun r => (h r).1,
      (adherent_iff_inter em).mpr fun r => (h r).2⟩⟩

theorem rational_union_graph (C : Complete F) (h : OpenSet A) :
    encode A = ZFSet.sUnion (family (fun V => RationalInterval V ∧ V ⊆ A)) :=
  (congrArg encode (open_rational_union em C h)).trans (family_union _)

end

end TratadoAnalisis.Chapter15
