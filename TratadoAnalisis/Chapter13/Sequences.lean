import TratadoAnalisis.Chapter12.RationalUniqueness
import TratadoAnalisis.Foundations.SetRelations

/-! §13.1. Los códigos naturales recorren todo ω. Cada familia de elementos
representa un único triple y se recupera de él por evaluación. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition

noncomputable section

variable {F : OrderedFieldData.{u}}

abbrev RealSeq (F : OrderedFieldData.{u}) := Nat → El F

def sequences (F : OrderedFieldData.{u}) := functionSpace omegaTA F.S

def graph (a : RealSeq F) := descend omegaTA natEncode a

theorem graph_function (a : RealSeq F) : IsFunctionTriple omegaTA F.S (graph a) := by
  apply descend_isFunction
  · intro n hn
    obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
    exact ⟨k, rfl⟩
  · exact fun _ _ h => congrArg a (natEncode_injective h)

theorem graph_mem (a : RealSeq F) : graph a ∈ sequences F :=
  TA_PRO_00014_mem_functionSpace_iff.mpr (graph_function a)

theorem term (a : RealSeq F) (n : Nat) :
    FunctionValue omegaTA F.S (graph a) (natEncode n) (a n).val :=
  descend_value (p := natEncode) (f := a) n (natEncode_mem_omegaTA n)

def evaluate {g : ZFSet.{u}} (hg : g ∈ sequences F) : RealSeq F :=
  fun n => readValue (TA_PRO_00014_mem_functionSpace_iff.mp hg) (natEncode_mem_omegaTA n)

theorem evaluate_graph (a : RealSeq F) : evaluate (graph_mem a) = a := by
  funext n
  exact read_eq _ _ (term a n)

theorem graph_evaluate {g : ZFSet.{u}} (hg : g ∈ sequences F) : graph (evaluate hg) = g :=
  (descend_unique (graph_function (evaluate hg)) (TA_PRO_00014_mem_functionSpace_iff.mp hg)
    (fun n => read_spec (F := F) _ (natEncode_mem_omegaTA n))).symm

theorem graph_injective {a b : RealSeq F} (h : graph a = graph b) : a = b := by
  funext n
  have v := term a n
  rw [h] at v
  exact El.ext (functionValue_unique (graph_mem b) (natEncode_mem_omegaTA n) v (term b n))

theorem sequence_eq_iff {g k : ZFSet.{u}} (hg : g ∈ sequences F) (hk : k ∈ sequences F) :
    g = k ↔ ∀ n, evaluate hg n = evaluate hk n := by
  refine ⟨?_, fun h => (graph_evaluate hg).symm.trans
    ((congrArg graph (funext h)).trans (graph_evaluate hk))⟩
  rintro rfl _
  rfl

/-- Operaciones genuinas en el espacio funcional, construidas por separación. -/
def binaryOp (op : El F → El F → El F) :=
  functionOfRelation (cartesianProductFoundational (sequences F) (sequences F)) (sequences F)
    (fun p c => ∃ a b : RealSeq F, p = ZFSet.pair (graph a) (graph b) ∧
      c = graph (fun n => op (a n) (b n)))

theorem binary_function (op : El F → El F → El F) :
    IsFunctionTriple (cartesianProductFoundational (sequences F) (sequences F))
      (sequences F) (binaryOp op) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro p hp
  obtain ⟨g, hg, k, hk, rfl⟩ := (ZFSet.mem_sep.mp hp).2
  let a := evaluate (F := F) hg
  let b := evaluate (F := F) hk
  have ha : graph a = g := graph_evaluate hg
  have hb : graph b = k := graph_evaluate hk
  refine ⟨_, ⟨graph_mem (fun n => op (a n) (b n)), a, b, by rw [ha, hb], rfl⟩, ?_⟩
  rintro _ ⟨_, x, y, e, rfl⟩
  obtain ⟨hx, hy⟩ := ZFSet.pair_injective e
  rw [graph_injective (hx.symm.trans ha.symm), graph_injective (hy.symm.trans hb.symm)]

theorem binary_value (op : El F → El F → El F) (a b : RealSeq F) :
    FunctionValue (cartesianProductFoundational (sequences F) (sequences F))
      (sequences F) (binaryOp op) (ZFSet.pair (graph a) (graph b))
      (graph (fun n => op (a n) (b n))) :=
  functionOfRelation_value_iff.mpr
    ⟨mem_cartesianProductFoundational.mpr ⟨graph_mem a, graph_mem b⟩,
      graph_mem _, a, b, rfl, rfl⟩

def unaryOp (op : El F → El F) :=
  functionOfRelation (sequences F) (sequences F) (fun g k =>
    ∃ a : RealSeq F, g = graph a ∧ k = graph (fun n => op (a n)))

theorem unary_function (op : El F → El F) :
    IsFunctionTriple (sequences F) (sequences F) (unaryOp op) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro g hg
  let a := evaluate (F := F) hg
  have ha : graph a = g := graph_evaluate hg
  refine ⟨_, ⟨graph_mem (fun n => op (a n)), a, ha.symm, rfl⟩, ?_⟩
  rintro _ ⟨_, b, e, rfl⟩
  rw [graph_injective (e.symm.trans ha.symm)]

theorem unary_value (op : El F → El F) (a : RealSeq F) :
    FunctionValue (sequences F) (sequences F) (unaryOp op) (graph a)
      (graph (fun n => op (a n))) :=
  functionOfRelation_value_iff.mpr ⟨graph_mem a, graph_mem _, a, rfl, rfl⟩

theorem pointwise (a b : RealSeq F) :
    let V := FunctionValue (cartesianProductFoundational (sequences F) (sequences F))
      (sequences F)
    let p := ZFSet.pair (graph a) (graph b)
    V (binaryOp (F := F) (· + ·)) p (graph (a + b)) ∧
    V (binaryOp (F := F) (· - ·)) p (graph (a - b)) ∧
    V (binaryOp (F := F) (· * ·)) p (graph (a * b)) ∧
    FunctionValue (sequences F) (sequences F) (unaryOp (F := F) (-·)) (graph a) (graph (-a)) :=
  ⟨binary_value _ a b, binary_value _ a b, binary_value _ a b, unary_value _ a⟩

def constant (x : El F) : RealSeq F := fun _ => x

def constants (F : OrderedFieldData.{u}) :=
  functionOfRelation F.S (sequences F) (fun v g => ∃ x : El F, v = x.val ∧ g = graph (constant x))

theorem constants_function (F : OrderedFieldData.{u}) :
    IsFunctionTriple F.S (sequences F) (constants F) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro v hv
  let x : El F := ⟨v, hv⟩
  refine ⟨_, ⟨graph_mem (constant x), x, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, y, e, rfl⟩
  rw [show y = x from El.ext e.symm]

theorem constants_value (x : El F) :
    FunctionValue F.S (sequences F) (constants F) x.val (graph (constant x)) :=
  functionOfRelation_value_iff.mpr ⟨x.mem, graph_mem _, x, rfl, rfl⟩

theorem constant_operations (x y : El F) :
    constant x + constant y = constant (x + y) ∧ -constant x = constant (-x) ∧
    constant x * constant y = constant (x * y) ∧ constant x - constant y = constant (x - y) :=
  ⟨rfl, rfl, rfl, rfl⟩

end

end TratadoAnalisis.Chapter13
