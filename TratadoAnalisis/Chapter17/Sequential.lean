import TratadoAnalisis.Chapter17.Core

/-! §17.2. La continuidad transporta toda sucesión convergente del dominio.
Para la recíproca se distingue el mínimo en una lista dada de la elección
numerable de puntos en partes arbitrarias de la recta. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionImage Foundations.FunctionComposition Foundations.IndexedFamily
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.UnaryQuotient (SurjectiveTriple)

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a : Point D} {f : RFun D}
variable {s e : RealSeq F} {ε : Rad F}

/-- A diferencia de la aproximación perforada, la sucesión puede visitar el centro. -/
def SeqContAt (f : RFun D) (a : Point D) :=
  ∀ s : RealSeq F, ∀ hs : ∀ n, s n ∈ D, s ⟶ᵣ a.val → mapSeq f s hs ⟶ᵣ f a

theorem seqCont_points : SeqContAt f a ↔
    ∀ t : Nat → Point D, (fun n => (t n).val) ⟶ᵣ a.val → (fun n => f (t n)) ⟶ᵣ f a :=
  ⟨fun h t k => h (fun n => (t n).val) (fun n => (t n).property) k,
    fun h s hs k => h (fun n => ⟨s n, hs n⟩) k⟩

theorem ContAt.sequential (h : ContAt f a) : SeqContAt f a := by
  intro s hs t ε hε
  obtain ⟨δ, k⟩ := h ⟨ε, hε⟩
  obtain ⟨N, b⟩ := t δ.val δ.property
  exact ⟨N, fun n hn => k ⟨s n, hs n⟩ (b n hn)⟩

theorem seq_range_iff :
    functionImage omegaTA F.S (graph s) omegaTA ⊆ encode D ↔ ∀ n, s n ∈ D := by
  constructor
  · exact fun h n => mem_encode.mp (h ((image_iff s (s n)).mpr ⟨n, rfl⟩))
  · intro h v hv
    have k := (mem_functionImage_iff.mp hv).1
    obtain ⟨n, p⟩ := (image_iff s ⟨v, k⟩).mp hv
    exact (mem_encode (x := ⟨v, k⟩)).mpr (p ▸ h n)

theorem enumerates_triple (he : Enumerates e D) :
    SurjectiveTriple omegaTA (encode D) (seqInto e D) := by
  refine ⟨seqInto_function (enumerated_mem he), ?_⟩
  intro v hv
  obtain ⟨x, rfl⟩ := arguments_cover D v hv
  obtain ⟨n, h⟩ := (he x.val).mp x.property
  unfold argument
  rw [← h]
  exact ⟨_, natEncode_mem_omegaTA n, intoPart_value n (natEncode_mem_omegaTA n)⟩

theorem rational_enumeration_triple (F : OrderedFieldData.{u}) :
    SurjectiveTriple omegaTA (rationalImage F) (seqInto (rationalList F) (rationalLine F)) := by
  rw [← rational_image]
  exact enumerates_triple (rational_enumeration F)

theorem seqCont_graph : SeqContAt f a ↔ ∀ g, ∀ hg : g ∈ sequences F,
    functionImage omegaTA F.S g omegaTA ⊆ encode D → GraphTends g a.val →
    GraphTends (composeTriple omegaTA (encode D) F.S (funTriple f) (seqInto (evaluate hg) D))
      (f a) := by
  constructor
  · intro h g hg m t
    have k : ∀ n, evaluate hg n ∈ D := seq_range_iff.mp (by rw [graph_evaluate]; exact m)
    rw [← mapSeq_triple f k, graph_tends_iff]
    exact h _ k (graph_tends_iff.mp (by rw [graph_evaluate]; exact t))
  · intro h s hs t
    have k := h _ (graph_mem s) (seq_range_iff.mpr hs) (graph_tends_iff.mpr t)
    rw [evaluate_graph, ← mapSeq_triple f hs, graph_tends_iff] at k
    exact k

theorem isolated_eventually_constant (h : Isolated D a.val) (hs : ∀ n, s n ∈ D)
    (t : s ⟶ᵣ a.val) : Eventual (fun n => s n = a.val) := by
  obtain ⟨_, r, k⟩ := h
  obtain ⟨N, b⟩ := t r.val r.property
  refine ⟨N, fun n hn => ?_⟩
  have m : s n ∈ ball a.val r ∩ D := ⟨b n hn, hs n⟩
  rw [k] at m
  exact m

def contViolators (f : RFun D) (a : Point D) (ε : Rad F) (n : Nat) : Set (El F) :=
  {x | ∃ hx : x ∈ D, x ∈ ball a.val (eta F n) ∧ ε.val ≤ mag (f ⟨x, hx⟩ - f a)}

theorem center_not_violator (f : RFun D) (a : Point D) (ε : Rad F) (n : Nat) :
    a.val ∉ contViolators f a ε n := by
  rintro ⟨_, _, h⟩
  exact not_lt_of_ge h (center (f a) ε)

/-- La exclusión del centro se deduce del error de salida. Esto permite
reutilizar los selectores del capítulo 16 sin exigir acumulación. -/
theorem contViolators_eq (f : RFun D) (a : Point D) (ε : Rad F) :
    contViolators f a ε = violators f a.val (f a) ε := by
  funext n
  apply Set.ext
  intro x
  constructor
  · intro h
    have ne : x ≠ a.val := fun e => center_not_violator f a ε n (e ▸ h)
    obtain ⟨hx, b, k⟩ := h
    exact ⟨hx, ne, b, k⟩
  · rintro ⟨hx, _, b, k⟩
    exact ⟨hx, b, k⟩

theorem contViolators_family (f : RFun D) (a : Point D) (ε : Rad F) :
    IsIndexedSetFamily omegaTA F.S (omegaFamily (contViolators f a ε)) ∧
    ∀ n, FunctionValue omegaTA (ZFSet.powerset F.S) (omegaFamily (contViolators f a ε))
      (natEncode n) (encode (contViolators f a ε n)) :=
  ⟨omega_family _, omega_value _⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em in
theorem cont_violations (h : ¬ ContAt f a) :
    ∃ ε : Rad F, ∀ n, (contViolators f a ε n).Nonempty := by
  apply recover_prop em
  intro k
  apply h
  intro ε
  apply recover_prop em
  intro bad
  apply k
  refine ⟨ε, fun n => recover_prop em fun empty => bad ⟨eta F n, fun x hx => ?_⟩⟩
  exact (split_lt em (mag (f x - f a)) ε.val).resolve_right
    fun l => empty ⟨x.val, x.property, hx, l⟩

include em in
/-- §17.2.3. El grafo de los índices mínimos es una función de ω en ω.
La enumeración compuesta con ella produce la sucesión de infractores. -/
theorem first_violator_graph (he : Enumerates e D)
    (h : ∀ n, (contViolators f a ε n).Nonempty) :
    ∃ g : ZFSet.{u}, IsFunctionTriple omegaTA omegaTA g ∧
      (∀ n i, AtIndex g n i ↔ LeastIndex (fun j => e j ∈ contViolators f a ε n) i) ∧
      ∃ s : RealSeq F, (∀ n, s n ∈ contViolators f a ε n) ∧
        graph s = composeTriple omegaTA omegaTA F.S (graph e) g := by
  rw [contViolators_eq] at h ⊢
  obtain ⟨s, hs, k⟩ := first_violators em he h
  let P := fun n j => e j ∈ violators f a.val (f a) ε n
  let g : ZFSet.{u} := functionOfRelation omegaTA omegaTA (fun x y =>
    ∃ n i : Nat, natEncode n = x ∧ natEncode i = y ∧ LeastIndex (P n) i)
  have fg : IsFunctionTriple omegaTA omegaTA g := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro x hx
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hx
    obtain ⟨i, p, _⟩ := k n
    refine ⟨_, ⟨natEncode_mem_omegaTA i, n, i, rfl, rfl, p⟩, ?_⟩
    rintro _ ⟨_, m, j, v, rfl, t⟩
    obtain rfl := natEncode_injective v
    exact congrArg natEncode (Nat.le_antisymm (t.2 _ p.1) (p.2 _ t.1))
  have ig (n i) : AtIndex g n i ↔ LeastIndex (P n) i := by
    rw [AtIndex, functionOfRelation_value_iff]
    refine ⟨?_, fun p => ⟨natEncode_mem_omegaTA _, natEncode_mem_omegaTA _, n, i, rfl, rfl, p⟩⟩
    rintro ⟨_, _, m, j, v, w, p⟩
    obtain rfl := natEncode_injective v
    obtain rfl := natEncode_injective w
    exact p
  refine ⟨g, fg, ig, s, hs, ?_⟩
  symm
  apply descend_unique (graph_function _) (composeTriple_isFunction fg (graph_function e))
  intro n
  obtain ⟨i, p, t⟩ := k n
  rw [t]
  exact (composeTriple_value_iff (natEncode_mem_omegaTA n) (graph_function e)).mpr
    ⟨_, natEncode_mem_omegaTA i, (ig n i).mpr p, term e i⟩

include em C

theorem cont_failure_iff :
    ¬ ContAt f a ↔ ∃ ε : Rad F, ∀ n, (contViolators f a ε n).Nonempty := by
  refine ⟨cont_violations em, ?_⟩
  rintro ⟨ε, k⟩ h
  obtain ⟨δ, t⟩ := h ε
  obtain ⟨n, hn⟩ := scale_ball em C a.val δ
  obtain ⟨x, hx, b, l⟩ := k n
  exact not_lt_of_ge l (t ⟨x, hx⟩ (hn b))

theorem cont_counterexample (he : Enumerates e D) (h : ¬ ContAt f a) :
    ∃ s : RealSeq F, ∃ hs : ∀ n, s n ∈ D, s ⟶ᵣ a.val ∧ ¬ mapSeq f s hs ⟶ᵣ f a := by
  obtain ⟨ε, k⟩ := cont_violations em h
  obtain ⟨_, _, _, s, t, _⟩ := first_violator_graph em he k
  rw [contViolators_eq] at t
  have hs := violators_admissible em C t
  exact ⟨s, hs.inDomain, hs.2, violates_not_tends t _⟩

theorem enumerated_continuity (he : Enumerates e D) : ContAt f a ↔ SeqContAt f a := by
  refine ⟨ContAt.sequential, fun h => recover_prop em fun k => ?_⟩
  obtain ⟨s, hs, t, p⟩ := cont_counterexample em C he k
  exact p (h s hs t)

theorem continuity_with_choice (cc : CountableChoice F) : ContAt f a ↔ SeqContAt f a := by
  refine ⟨ContAt.sequential, fun h => recover_prop em fun k => ?_⟩
  obtain ⟨ε, t⟩ := cont_violations em k
  obtain ⟨s, hs⟩ := cc _ t
  rw [contViolators_eq] at hs
  have p := violators_admissible em C hs
  exact violates_not_tends hs p.inDomain (h s p.inDomain p.2)

theorem rational_continuity {g : RFun (rationalLine F)} {x : Point (rationalLine F)} :
    ContAt g x ↔ SeqContAt g x :=
  enumerated_continuity em C (rational_enumeration F)

end

end TratadoAnalisis.Chapter17
