import TratadoAnalisis.Chapter13.CauchyCriterion

/-! §13.9. Un selector es un triple de ω en ω. Su evaluación sobre códigos
es relacional, de modo que extraer una subsucesión no requiere decodificar
una familia de naturales por elección. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition
open Foundations.FunctionInverse

noncomputable section

variable {F : OrderedFieldData.{u}}


def AtIndex (g : ZFSet.{u}) (i j : Nat) :=
  FunctionValue omegaTA omegaTA g (natEncode i) (natEncode j)

structure Selector where
  fn : ZFSet.{u}
  functional : IsFunctionTriple omegaTA omegaTA fn
  strict : ∀ ⦃i j m n⦄, i < j → AtIndex fn i m → AtIndex fn j n → m < n

variable {φ ψ : Selector.{u}} {i j m n : Nat}

theorem Selector.total (φ : Selector.{u}) (i : Nat) : ∃ n, AtIndex φ.fn i n := by
  obtain ⟨v, ⟨hv, h⟩, _⟩ := functionValue_exists_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr φ.functional) (natEncode_mem_omegaTA i)
  obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hv
  exact ⟨n, h⟩

theorem Selector.inj (φ : Selector.{u}) (a : AtIndex φ.fn i m) (b : AtIndex φ.fn j m) :
    i = j := by
  rcases Nat.lt_trichotomy i j with l | e | l
  · exact (Nat.lt_irrefl m (φ.strict l a b)).elim
  · exact e
  · exact (Nat.lt_irrefl m (φ.strict l b a)).elim

theorem Selector.injective (φ : Selector.{u}) : InjectiveTriple omegaTA omegaTA φ.fn := by
  refine ⟨φ.functional, ?_⟩
  intro v w t h k
  obtain ⟨i, rfl⟩ := exists_natEncode_eq_of_mem (value_domain φ.functional h)
  obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem (value_domain φ.functional k)
  obtain ⟨m, rfl⟩ := exists_natEncode_eq_of_mem
    (functionValue_mem (TA_PRO_00014_mem_functionSpace_iff.mpr φ.functional) h)
  exact congrArg natEncode (φ.inj h k)

theorem Selector.growth (φ : Selector.{u}) (h : AtIndex φ.fn i m) : i ≤ m := by
  induction i generalizing m with
  | zero => exact Nat.zero_le m
  | succ i ih =>
    obtain ⟨k, t⟩ := φ.total i
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih t) (φ.strict (Nat.lt_succ_self i) t h))

theorem Selector.cofinal (φ : Selector.{u}) (h : AtIndex φ.fn i m) (k : n ≤ i) : n ≤ m :=
  le_trans k (φ.growth h)

/-- Un predicado funcional estricto determina el grafo por separación en ω × ω. -/
theorem selector_of_rule (R : Nat → Nat → Prop) (total : ∀ i, ∃! m, R i m)
    (inc : ∀ ⦃i j m n⦄, i < j → R i m → R j n → m < n) :
    ∃ φ : Selector.{u}, ∀ i m, AtIndex φ.fn i m ↔ R i m := by
  let g : ZFSet.{u} := functionOfRelation omegaTA omegaTA (fun x y =>
    ∃ i m : Nat, natEncode i = x ∧ natEncode m = y ∧ R i m)
  have f : IsFunctionTriple omegaTA omegaTA g := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro x hx
    obtain ⟨i, rfl⟩ := exists_natEncode_eq_of_mem hx
    obtain ⟨m, hm, hu⟩ := total i
    refine ⟨_, ⟨natEncode_mem_omegaTA m, i, m, rfl, rfl, hm⟩, ?_⟩
    rintro _ ⟨_, j, n, e, rfl, t⟩
    obtain rfl := natEncode_injective e
    exact congrArg natEncode (hu n t)
  have iffval : ∀ i m, AtIndex g i m ↔ R i m := by
    intro i m
    rw [AtIndex, functionOfRelation_value_iff]
    refine ⟨?_, fun t => ⟨natEncode_mem_omegaTA _, natEncode_mem_omegaTA _, i, m, rfl, rfl, t⟩⟩
    rintro ⟨_, _, j, n, e, l, t⟩
    obtain rfl := natEncode_injective e
    obtain rfl := natEncode_injective l
    exact t
  exact ⟨⟨g, f, fun _ _ _ _ h a b => inc h ((iffval _ _).mp a) ((iffval _ _).mp b)⟩, iffval⟩

theorem selector_comp_iff :
    AtIndex (composeTriple omegaTA omegaTA omegaTA φ.fn ψ.fn) i n ↔
      ∃ j, AtIndex ψ.fn i j ∧ AtIndex φ.fn j n := by
  rw [AtIndex, composeTriple_value_iff (natEncode_mem_omegaTA i) φ.functional]
  constructor
  · rintro ⟨v, hv, h, k⟩
    obtain ⟨j, rfl⟩ := exists_natEncode_eq_of_mem hv
    exact ⟨j, h, k⟩
  · rintro ⟨j, h, k⟩
    exact ⟨_, natEncode_mem_omegaTA j, h, k⟩

def Selector.comp (φ ψ : Selector.{u}) : Selector.{u} where
  fn := composeTriple omegaTA omegaTA omegaTA φ.fn ψ.fn
  functional := composeTriple_isFunction ψ.functional φ.functional
  strict := by
    intro i j m n lt h k
    obtain ⟨_, s, t⟩ := selector_comp_iff.mp h
    obtain ⟨_, v, w⟩ := selector_comp_iff.mp k
    exact φ.strict (ψ.strict lt s v) t w

variable {a b c : RealSeq F} {x y z : El F}

def extract (a : RealSeq F) (φ : Selector.{u}) : RealSeq F :=
  evaluate (TA_PRO_00014_mem_functionSpace_iff.mpr
    (composeTriple_isFunction φ.functional (graph_function a)))

theorem graph_extract (a : RealSeq F) (φ : Selector.{u}) :
    graph (extract a φ) = composeTriple omegaTA omegaTA F.S (graph a) φ.fn :=
  graph_evaluate _

theorem extract_at (a : RealSeq F) (h : AtIndex φ.fn i n) : extract a φ i = a n := by
  have t := term (extract a φ) i
  rw [graph_extract] at t
  exact El.ext (functionValue_unique
    (TA_PRO_00014_mem_functionSpace_iff.mpr (composeTriple_isFunction φ.functional (graph_function a)))
    (natEncode_mem_omegaTA i) t ((composeTriple_value_iff (natEncode_mem_omegaTA i)
      (graph_function a)).mpr ⟨_, natEncode_mem_omegaTA n, h, term a n⟩))

def Subsequence (a b : RealSeq F) := ∃ φ, b = extract a φ

theorem subsequence_iff : Subsequence a b ↔
    ∃ φ : Selector.{u}, graph b = composeTriple omegaTA omegaTA F.S (graph a) φ.fn := by
  simp only [Subsequence, ← graph_extract]
  exact exists_congr fun _ => ⟨congrArg graph, graph_injective⟩

theorem tail_subsequence (a : RealSeq F) (N : Nat) : Subsequence a (tail a N) := by
  obtain ⟨φ, h⟩ := selector_of_rule.{u} (fun i j => j = N + i)
    (fun _ => ⟨_, rfl, fun _ k => k⟩) (by intros; omega)
  refine ⟨φ, funext fun i => ?_⟩
  exact (extract_at a ((h i _).mpr rfl)).symm

theorem extract_comp (a : RealSeq F) (φ ψ : Selector.{u}) :
    extract (extract a φ) ψ = extract a (φ.comp ψ) := by
  funext i
  obtain ⟨m, h⟩ := ψ.total i
  obtain ⟨n, k⟩ := φ.total m
  have t : AtIndex (φ.comp ψ).fn i n := selector_comp_iff.mpr ⟨_, h, k⟩
  rw [extract_at _ h, extract_at _ k, extract_at _ t]

theorem Subsequence.trans (h : Subsequence a b) (k : Subsequence b c) : Subsequence a c := by
  obtain ⟨φ, rfl⟩ := h
  obtain ⟨ψ, rfl⟩ := k
  exact ⟨_, extract_comp a φ ψ⟩

theorem Subsequence.refl (a : RealSeq F) : Subsequence a a := by
  have eq : tail a 0 = a := funext fun i => congrArg a (Nat.zero_add i)
  have t := tail_subsequence a 0
  rwa [eq] at t

theorem Subsequence.tends (h : Subsequence a b) (k : a ⟶ᵣ x) : b ⟶ᵣ x := by
  obtain ⟨φ, rfl⟩ := h
  intro ε e
  obtain ⟨N, l⟩ := k ε e
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨n, t⟩ := φ.total i
  rw [extract_at _ t]
  exact l n (φ.cofinal t hi)

theorem Subsequence.bounded (h : Subsequence a b) (k : Bounded a) : Bounded b := by
  obtain ⟨φ, rfl⟩ := h
  obtain ⟨M, e, l⟩ := bounded_iff.mp k
  refine bounded_iff.mpr ⟨M, e, fun i => ?_⟩
  obtain ⟨n, t⟩ := φ.total i
  rw [extract_at _ t]
  exact l n

theorem Subsequence.cauchy (h : Subsequence a b) (k : IsCauchy a) : IsCauchy b := by
  obtain ⟨φ, rfl⟩ := h
  intro ε e
  obtain ⟨N, l⟩ := k ε e
  refine ⟨N, fun i j hi hj => ?_⟩
  obtain ⟨m, t⟩ := φ.total i
  obtain ⟨n, s⟩ := φ.total j
  rw [extract_at _ t, extract_at _ s]
  exact l m n (φ.cofinal t hi) (φ.cofinal s hj)

theorem tends_iff_subsequences : a ⟶ᵣ x ↔ ∀ b, Subsequence a b → b ⟶ᵣ x :=
  ⟨fun h _ k => k.tends h, fun h => h a (Subsequence.refl a)⟩

end

end TratadoAnalisis.Chapter13
