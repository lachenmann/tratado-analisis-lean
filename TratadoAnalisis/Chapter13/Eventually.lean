import TratadoAnalisis.Chapter13.Sequences

/-! §13.2. Segmentos finales, colas y equivalencia eventual. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition
open Integers.Order Foundations.SetRelations

noncomputable section

variable {F : OrderedFieldData.{u}}

def segment (N : Nat) : ZFSet.{u} := ZFSet.sep (NatLETA (natEncode N)) omegaTA

theorem mem_segment (n N : Nat) : natEncode.{u} n ∈ segment N ↔ N ≤ n :=
  ⟨fun h => (NatLETA_natEncode_iff N n).mp (ZFSet.mem_sep.mp h).2,
    fun h => ZFSet.mem_sep.mpr ⟨natEncode_mem_omegaTA n, (NatLETA_natEncode_iff _ _).mpr h⟩⟩

theorem segment_self (N : Nat) : natEncode.{u} N ∈ segment N := (mem_segment N N).mpr le_rfl

theorem segment_mono {N M : Nat} (h : N ≤ M) : segment.{u} M ⊆ segment N := by
  intro i hi
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem (ZFSet.mem_sep.mp hi).1
  exact (mem_segment _ _).mpr (le_trans h ((mem_segment _ _).mp hi))

def tail (a : RealSeq F) (N : Nat) : RealSeq F := fun k => a (N + k)

def Eventual (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

def EventualSet (A : ZFSet.{u}) : Prop := A ⊆ omegaTA ∧ ∃ N, segment N ⊆ A

def indices (P : Nat → Prop) : ZFSet.{u} :=
  ZFSet.sep (fun i => ∃ n : Nat, natEncode n = i ∧ P n) omegaTA

theorem mem_indices (P : Nat → Prop) (n : Nat) : natEncode.{u} n ∈ indices P ↔ P n := by
  refine ⟨fun h => ?_, fun h => ZFSet.mem_sep.mpr ⟨natEncode_mem_omegaTA n, n, rfl, h⟩⟩
  obtain ⟨k, e, hk⟩ := (ZFSet.mem_sep.mp h).2
  exact natEncode_injective e ▸ hk

theorem eventualSet_iff {A : ZFSet.{u}} (h : A ⊆ omegaTA) :
    EventualSet A ↔ Eventual (fun n => natEncode n ∈ A) := by
  constructor
  · rintro ⟨_, N, hN⟩
    exact ⟨N, fun n hn => hN ((mem_segment n N).mpr hn)⟩
  · rintro ⟨N, hN⟩
    refine ⟨h, N, ?_⟩
    intro i hi
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem (ZFSet.mem_sep.mp hi).1
    exact hN n ((mem_segment n N).mp hi)

variable {P Q : Nat → Prop} {a b c : RealSeq F}

theorem Eventual.all (h : ∀ n, P n) : Eventual P := ⟨0, fun n _ => h n⟩

theorem Eventual.witness (h : Eventual P) : ∃ n, P n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn n le_rfl⟩

theorem Eventual.mono (h : Eventual P) (f : ∀ n, P n → Q n) : Eventual Q := by
  obtain ⟨N, t⟩ := h
  exact ⟨N, fun n hn => f n (t n hn)⟩

theorem Eventual.and (h : Eventual P) (k : Eventual Q) :
    Eventual (fun n => P n ∧ Q n) := by
  obtain ⟨N, t⟩ := h
  obtain ⟨M, s⟩ := k
  exact ⟨N + M, fun n hn => ⟨t n (by omega), s n (by omega)⟩⟩

theorem eventual_indices (P : Nat → Prop) : EventualSet (indices.{u} P) ↔ Eventual P := by
  rw [eventualSet_iff (A := indices.{u} P) (fun _ h => (ZFSet.mem_sep.mp h).1)]
  exact ⟨fun h => h.mono (fun n => (mem_indices P n).mp),
    fun h => h.mono (fun n => (mem_indices P n).mpr)⟩

theorem eventual_univ : EventualSet omegaTA.{u} :=
  (eventualSet_iff (fun _ h => h)).mpr (Eventual.all natEncode_mem_omegaTA)

theorem EventualSet.mono {A B : ZFSet.{u}} (h : EventualSet A) (s : A ⊆ B)
    (hb : B ⊆ omegaTA) : EventualSet B := by
  obtain ⟨_, N, t⟩ := h
  exact ⟨hb, N, fun _ hi => s (t hi)⟩

theorem EventualSet.inter {A B : ZFSet.{u}} (ha : EventualSet A) (hb : EventualSet B) :
    EventualSet (A ∩ B) := by
  obtain ⟨sa, N, t⟩ := ha
  obtain ⟨_, M, s⟩ := hb
  refine ⟨fun _ h => sa (ZFSet.mem_inter.mp h).1, N + M, ?_⟩
  intro i hi
  exact ZFSet.mem_inter.mpr ⟨t (segment_mono (Nat.le_add_right N M) hi),
    s (segment_mono (Nat.le_add_left M N) hi)⟩

def Agree (a b : RealSeq F) := Eventual (fun n => a n = b n)

theorem Agree.refl (a : RealSeq F) : Agree a a := Eventual.all fun _ => rfl

theorem Agree.symm (h : Agree a b) : Agree b a :=
  Eventual.mono h fun _ e => e.symm

theorem Agree.trans (h : Agree a b) (k : Agree b c) : Agree a c :=
  (Eventual.and h k).mono fun _ e => e.1.trans e.2

def agreement (F : OrderedFieldData.{u}) :=
  ZFSet.sep (fun p => ∃ a b : RealSeq F, p = ZFSet.pair (graph a) (graph b) ∧ Agree a b)
    (cartesianProductFoundational (sequences F) (sequences F))

theorem mem_agreement {g k : ZFSet.{u}} (hg : g ∈ sequences F) (hk : k ∈ sequences F) :
    Relates (agreement F) g k ↔ Agree (evaluate hg) (evaluate hk) := by
  constructor
  · intro h
    obtain ⟨x, y, e, hxy⟩ := (ZFSet.mem_sep.mp h).2
    obtain ⟨ex, ey⟩ := ZFSet.pair_injective e
    rw [graph_injective ((graph_evaluate hg).trans ex),
      graph_injective ((graph_evaluate hk).trans ey)]
    exact hxy
  · exact fun h => ZFSet.mem_sep.mpr ⟨mem_cartesianProductFoundational.mpr ⟨hg, hk⟩,
      evaluate hg, evaluate hk, by rw [graph_evaluate, graph_evaluate], h⟩

theorem agreement_equivalence (F : OrderedFieldData.{u}) :
    IsEquivalenceRelation (sequences F) (agreement F) :=
  ⟨fun _ h => (ZFSet.mem_sep.mp h).1, fun _ h => (mem_agreement h h).mpr (Agree.refl _),
    fun _ h _ k t => (mem_agreement k h).mpr ((mem_agreement h k).mp t).symm,
    fun _ h _ k _ l t s => (mem_agreement h l).mpr
      (((mem_agreement h k).mp t).trans ((mem_agreement k l).mp s))⟩

theorem agree_iff_tail : Agree a b ↔ ∃ N, tail a N = tail b N := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, funext fun k => h (N + k) (Nat.le_add_right _ _)⟩
  · rintro ⟨N, e⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact congrFun e k

end

end TratadoAnalisis.Chapter13
