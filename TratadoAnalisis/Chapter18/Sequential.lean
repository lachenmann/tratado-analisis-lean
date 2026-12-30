import TratadoAnalisis.Chapter18.HeineBorel

/-! §18.4. La compacidad secuencial se formula con los selectores de §13.9.
Sólo el recíproco utiliza elección numerable de reales. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {K A B D : Set (El F)}

open Foundations.FunctionComposition Naturals.Foundational

def SeqCompact (K : Set (El F)) :=
  ∀ a : RealSeq F, (∀ n, a n ∈ K) →
    ∃ (φ : Selector.{u}) (x : El F), x ∈ K ∧ extract a φ ⟶ᵣ x

theorem seqCompact_graph : SeqCompact K ↔
    ∀ g, ∀ h : g ∈ sequences F, (∀ n, evaluate h n ∈ K) →
      ∃ (φ : Selector.{u}) (x : El F), x ∈ K ∧
        GraphTends (composeTriple omegaTA omegaTA F.S g φ.fn) x := by
  constructor
  · intro t g h hg
    obtain ⟨φ, x, hx, k⟩ := t (evaluate h) hg
    refine ⟨φ, x, hx, ?_⟩
    have p := graph_tends_iff.mpr k
    rw [graph_extract, graph_evaluate] at p
    exact p
  · intro t a ha
    obtain ⟨φ, x, hx, k⟩ := t (graph a) (graph_mem a) (by rw [evaluate_graph]; exact ha)
    exact ⟨φ, x, hx, graph_tends_iff.mp (by rw [graph_extract]; exact k)⟩

theorem seqCompact_empty : SeqCompact (∅ : Set (El F)) :=
  fun _ h => False.elim (h 0)

/-- La unicidad del límite ya da cerradura secuencial sin elección. -/
theorem SeqCompact.seqClosed (em : ∀ p : Prop, p ∨ ¬p) (h : SeqCompact K) : SeqClosed K := by
  rintro x ⟨a, ha, t⟩
  obtain ⟨φ, y, hy, k⟩ := h a ha
  have s : Subsequence a (extract a φ) := ⟨φ, rfl⟩
  exact limit_unique em k (s.tends t) ▸ hy

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem Compact.sequential (h : Compact K) : SeqCompact K := by
  intro a ha
  obtain ⟨M, hm, b⟩ := bounded_inclusion_iff.mp (h.bounded em C)
  have hb : Bounded a := bounded_iff.mpr ⟨M, hm, fun n => b ⟨a n, ha n⟩⟩
  obtain ⟨φ, x, t⟩ := bolzano_weierstrass em C hb
  refine ⟨φ, x, closed_seq em h.closed ⟨extract a φ, ?_, t⟩, t⟩
  intro n
  obtain ⟨i, hi⟩ := φ.total n
  rw [extract_at a hi]
  exact ha i

omit em C in
def outside (K : Set (El F)) (n : Nat) := {x ∈ K | num F n < mag x}

omit em C in
theorem outside_family (K : Set (El F)) :
    Foundations.IndexedFamily.IsIndexedSetFamily omegaTA F.S (omegaFamily (outside K)) ∧
    ∀ n, partAt F (omega_family (outside K))
      (Naturals.ArithmeticBridge.natEncode_mem_omegaTA n) = outside K n :=
  ⟨omega_family _, omega_read _⟩

theorem SeqCompact.bounded (cc : CountableChoice F) (h : SeqCompact K) :
    BoundedDomain K := by
  apply recover_prop em
  intro unb
  have ne (n : Nat) : (outside K n).Nonempty := by
    apply recover_prop em
    intro hn
    apply unb
    refine ⟨-num F n, num F n, fun x hx => (mag_le _ _).mp ?_⟩
    exact le_of_no_lt em fun k => hn ⟨x, hx, k⟩
  obtain ⟨a, ha⟩ := cc (outside K) ne
  obtain ⟨φ, x, _, t⟩ := h a fun n => (ha n).1
  obtain ⟨M, _, b⟩ := bounded_iff.mp t.bounded
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := numerals_unbounded em C M
  obtain ⟨n, hn⟩ := φ.total k
  have t' := b k
  rw [extract_at a hn] at t'
  exact not_lt_of_ge t' (lt_trans (lt_of_lt_of_le (show M < num F k from hk)
    ((num_le F k n).mp (φ.growth hn))) (ha n).2)

theorem SeqCompact.closed (cc : CountableChoice F) (h : SeqCompact K) : ClosedSet K :=
  (under_countable_choice em C cc K).2.2.2.2.1.mpr (h.seqClosed em)

theorem sequential_heine_borel (cc : CountableChoice F) :
    (Compact K ↔ ClosedSet K ∧ BoundedDomain K) ∧ (Compact K ↔ SeqCompact K) := by
  refine ⟨heine_borel em C, fun h => h.sequential em C, fun h => ?_⟩
  exact (heine_borel em C).mpr ⟨h.closed em C cc, h.bounded em C cc⟩

end

end TratadoAnalisis.Chapter18
