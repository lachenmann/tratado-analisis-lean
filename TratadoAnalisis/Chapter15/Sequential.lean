import TratadoAnalisis.Chapter15.Frontier

/-! §§15.8.3–5 y 15.8.8. Clausura secuencial, visitas y criterios directos. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

def seqClosure (A : Set (El F)) : Set (El F) :=
  {x | ∃ a : RealSeq F, (∀ n, a n ∈ A) ∧ a ⟶ᵣ x}

theorem seq_graph : x ∈ seqClosure A ↔
    ∃ g, ∃ h : g ∈ sequences F, (∀ n, evaluate h n ∈ A) ∧ GraphTends g x := by
  constructor
  · rintro ⟨a, ha, t⟩
    exact ⟨graph a, graph_mem a, by rw [evaluate_graph]; exact ha, graph_tends_iff.mpr t⟩
  · rintro ⟨g, h, a, t⟩
    exact ⟨evaluate h, a, graph_tends_iff.mp (by rw [graph_evaluate]; exact t)⟩

theorem sub_seq : A ⊆ seqClosure A :=
  fun x h => ⟨constant x, fun _ => h, tends_constant x⟩

theorem seq_sub : seqClosure A ⊆ closure A := by
  rintro x ⟨a, h, t⟩ r
  obtain ⟨N, k⟩ := t r.val r.property
  exact ⟨a N, h N, k N le_rfl⟩

theorem seq_mono (h : A ⊆ B) : seqClosure A ⊆ seqClosure B := by
  rintro x ⟨a, ha, t⟩
  exact ⟨a, fun n => h (ha n), t⟩

theorem seq_empty (F : OrderedFieldData.{u}) : seqClosure (∅ : Set (El F)) = ∅ := by
  apply empty_by
  rintro _ ⟨_, h, _⟩
  exact h 0

theorem seq_all (F : OrderedFieldData.{u}) : seqClosure (Set.univ : Set (El F)) = Set.univ :=
  Set.Subset.antisymm (fun _ _ => trivial) sub_seq

theorem seq_acc (h : x ∈ seqClosure (A \ {x})) : x ∈ derived A := seq_sub h

def BothSides (A : Set (El F)) (x : El F) :=
  ∃ a b : RealSeq F, (∀ n, a n ∈ A ∧ b n ∉ A) ∧ a ⟶ᵣ x ∧ b ⟶ᵣ x

theorem sides_iff : BothSides A x ↔ x ∈ seqClosure A ∧ x ∈ seqClosure Aᶜ := by
  constructor
  · rintro ⟨a, b, h, k, l⟩
    exact ⟨⟨a, fun n => (h n).1, k⟩, ⟨b, fun n => (h n).2, l⟩⟩
  · rintro ⟨⟨a, h, k⟩, ⟨b, t, l⟩⟩
    exact ⟨a, b, fun n => ⟨h n, t n⟩, k, l⟩

theorem seq_frontier (h : BothSides A x) : x ∈ frontier A :=
  ⟨seq_sub (sides_iff.mp h).1, seq_sub (sides_iff.mp h).2⟩

def SeqClosed (A : Set (El F)) := seqClosure A ⊆ A
def SeqOpen (A : Set (El F)) :=
  ∀ (a : RealSeq F) (x : El F), a ⟶ᵣ x → x ∈ A → Eventual (fun n => a n ∈ A)

theorem closed_seq (em : ∀ p : Prop, p ∨ ¬p) (h : ClosedSet A) : SeqClosed A :=
  fun _ t => least_closed em h (fun _ a => a) (seq_sub t)

theorem open_seq (h : OpenSet A) : SeqOpen A := by
  intro a x t b
  obtain ⟨r, k⟩ := h x b
  obtain ⟨N, v⟩ := t r.val r.property
  exact ⟨N, fun n hn => k (v n hn)⟩

theorem seq_open_all (F : OrderedFieldData.{u}) : SeqOpen (Set.univ : Set (El F)) :=
  open_seq (open_all F)

theorem seq_closed_empty (F : OrderedFieldData.{u}) : SeqClosed (∅ : Set (El F)) := by
  rintro _ ⟨_, h, _⟩
  exact h 0

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem visits_seq {a : RealSeq F} (t : a ⟶ᵣ x)
    (h : ∀ N : Nat, ∃ n ≥ N, a n ∈ A) : x ∈ seqClosure A := by
  obtain ⟨φ, k⟩ := least_selector.{u} em (P := fun _ n => a n ∈ A) (fun _ => h)
  have s : Subsequence a (extract a φ) := ⟨φ, rfl⟩
  refine ⟨_, ?_, s.tends t⟩
  intro i
  obtain ⟨n, hn⟩ := φ.total i
  rw [extract_at a hn]
  exact picks_hit ((k i n).mp hn)

theorem seq_union (A B : Set (El F)) : seqClosure (A ∪ B) = seqClosure A ∪ seqClosure B := by
  apply Set.Subset.antisymm
  · rintro x ⟨a, ha, t⟩
    rcases em (∀ N : Nat, ∃ n ≥ N, a n ∈ A) with h | h
    · exact Or.inl (visits_seq em t h)
    right
    apply visits_seq em t
    intro N
    apply recover_prop em
    intro k
    apply h
    intro M
    exact ⟨M + N, Nat.le_add_right _ _, (ha _).resolve_right
      (fun b => k ⟨M + N, Nat.le_add_left _ _, b⟩)⟩
  · rintro x (h | h)
    · exact seq_mono (A := A) (fun _ a => Or.inl a) h
    · exact seq_mono (A := B) (fun _ a => Or.inr a) h

theorem closed_of_seq (k : closure A ⊆ seqClosure A) : ClosedSet A ↔ SeqClosed A :=
  ⟨closed_seq em, fun h => (closed_iff em).mpr
    (Set.Subset.antisymm (fun _ t => h (k t)) sub_closure)⟩

theorem open_of_seq (k : closure Aᶜ ⊆ seqClosure Aᶜ) : OpenSet A ↔ SeqOpen A := by
  refine ⟨open_seq, fun h => (closed_compl em).mp ((closed_of_seq em k).mpr ?_)⟩
  rintro x ⟨a, b, t⟩ p
  obtain ⟨n, l⟩ := (h a x t p).witness
  exact b n l

end

end TratadoAnalisis.Chapter15
