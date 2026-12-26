import TratadoAnalisis.Chapter14.Roots

/-! §§14.3 y 14.9. Grafos de la potenciación y de las raíces de índice positivo. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

def powerPair (t : El F × Nat) := ZFSet.pair t.1.val (natEncode t.2)

def powerMap (F : OrderedFieldData.{u}) := descend
  (cartesianProductFoundational F.S omegaTA) powerPair (fun t : El F × Nat => powers t.1 t.2)

theorem power_function (F : OrderedFieldData.{u}) :
    IsFunctionTriple (cartesianProductFoundational F.S omegaTA) F.S (powerMap F) := by
  apply descend_isFunction
  · intro v hv
    obtain ⟨x, hx, i, hi, rfl⟩ := (ZFSet.mem_sep.mp hv).2
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
    exact ⟨(⟨x,hx⟩,n), rfl⟩
  · intro s t h
    obtain ⟨p,k⟩ := ZFSet.pair_injective h
    have e : s = t := Prod.ext (El.ext p) (natEncode_injective k)
    rw [e]

theorem power_value (x : El F) (n : Nat) :
    FunctionValue (cartesianProductFoundational F.S omegaTA) F.S (powerMap F)
      (ZFSet.pair x.val (natEncode n)) (powers x n).val :=
  descend_value (p := powerPair) (f := fun t : El F × Nat => powers t.1 t.2)
    (x,n) (mem_cartesianProductFoundational.mpr ⟨x.mem, natEncode_mem_omegaTA n⟩)

def nonnegativeSet (F : OrderedFieldData.{u}) := ZFSet.sep (F.ord F.z) F.S

def rootDomain (F : OrderedFieldData.{u}) :=
  cartesianProductFoundational (segment 1) (nonnegativeSet F)

abbrev RootInput (F : OrderedFieldData.{u}) := Nat × {x : El F // 0 ≤ x}

def rootPair (t : RootInput F) := ZFSet.pair (natEncode (t.1+1)) t.2.val.val

theorem rootPair_mem (t : RootInput F) : rootPair t ∈ rootDomain F :=
  mem_cartesianProductFoundational.mpr ⟨(mem_segment _ _).mpr (Nat.succ_pos _),
    ZFSet.mem_sep.mpr ⟨t.2.val.mem, t.2.property⟩⟩

theorem rootPair_cover (v : ZFSet.{u}) (h : v ∈ rootDomain F) : ∃ t : RootInput F, v = rootPair t := by
  unfold rootDomain at h
  obtain ⟨i, hi, y, hy, rfl⟩ := (ZFSet.mem_sep.mp h).2
  have mem : i ∈ omegaTA := (ZFSet.mem_sep.mp (show i ∈ ZFSet.sep _ omegaTA from hi)).1
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem mem
  unfold nonnegativeSet at hy
  obtain ⟨m, p⟩ := ZFSet.mem_sep.mp hy
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 ((mem_segment 0 1).mp hi)).elim
  | succ n => exact ⟨(n, ⟨⟨y,m⟩, p⟩), rfl⟩

theorem rootPair_injective {s t : RootInput F} (h : rootPair s = rootPair t) : s = t := by
  obtain ⟨i,j⟩ := ZFSet.pair_injective h
  exact Prod.ext (Nat.succ.inj (natEncode_injective i)) (Subtype.ext (El.ext j))

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

def rootMap := descend (rootDomain F) rootPair
  (fun t : RootInput F => root em C t.2.property t.1)

theorem root_function : IsFunctionTriple (rootDomain F) F.S (rootMap em C) := by
  apply descend_isFunction rootPair_cover
  intro s t h
  rw [rootPair_injective h]

theorem root_value (h : 0 ≤ x) (n : Nat) :
    FunctionValue (rootDomain F) F.S (rootMap em C)
      (ZFSet.pair (natEncode (n+1)) x.val) (root em C h n).val :=
  descend_value (p := rootPair) (f := fun t : RootInput F => root em C t.2.property t.1)
    (n, ⟨x,h⟩) (rootPair_mem _)

theorem root_power (h : 0 ≤ x) (n : Nat) :
    root em C (power_nn h (n+1)) n = x :=
  (root_exists em C (power_nn h (n+1)) n).unique (root_spec em C _ _) ⟨h,rfl⟩

theorem roots_function :
    IsFunctionTriple (sequences F) (sequences F) (onSequences (roots em C)) :=
  operator_function _

end

end TratadoAnalisis.Chapter14
