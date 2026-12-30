import TratadoAnalisis.Chapter23.Graphs
import TratadoAnalisis.Chapter23.Continuity

/-! §23.6. Sumación de funciones mediante sus evaluaciones numéricas. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

variable {s t : FunSeq D} {f : RFun D}

def partialSums (s : FunSeq D) : FunSeq D := fun n x => sums (atPoint s x) n

theorem partial_zero (s : FunSeq D) : partialSums s 0 = s 0 := rfl

theorem partial_step (s : FunSeq D) (n : Nat) :
    partialSums s (n+1) = addFun (partialSums s n) (s (n+1)) := rfl

theorem partial_unique (h : t 0 = s 0) (k : ∀ n, t (n+1) = addFun (t n) (s (n+1))) :
    t = partialSums s := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [k, ih, partial_step]

theorem partial_cont (h : ∀ n, Cont (s n)) (n : Nat) : Cont (partialSums s n) := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact ih.add (h _)

def PointwiseSummable (s : FunSeq D) := ∃ f, Pointwise (partialSums s) f
def UniformSummable (s : FunSeq D) := ∃ f, UniformLimit (partialSums s) f
def magnitudes (s : FunSeq D) : FunSeq D := fun n => absFun (s n)

theorem pointwise_series (em : ∀ p : Prop, p ∨ ¬p) :
    PointwiseSummable s ↔ ∀ x, Summable (atPoint s x) :=
  pointwise_iff em (s := partialSums s)

def seriesSum (em : ∀ p : Prop, p ∨ ¬p) (h : PointwiseSummable s) : RFun D :=
  fun x => total em ((pointwise_series em).mp h x)

theorem seriesSum_spec (em : ∀ p : Prop, p ∨ ¬p) (h : PointwiseSummable s) :
    Pointwise (partialSums s) (seriesSum em h) :=
  fun _ => sums_total em _

theorem UniformSummable.pointwise (h : UniformSummable s) : PointwiseSummable s := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.pointwise⟩

theorem UniformSummable.sum_limit (em : ∀ p : Prop, p ∨ ¬p) (h : UniformSummable s) :
    UniformLimit (partialSums s) (seriesSum em h.pointwise) := by
  obtain ⟨f, hf⟩ := h
  exact hf.pointwise.unique em (seriesSum_spec em _) ▸ hf

def functionBlock (s : FunSeq D) (n m : Nat) : RFun D :=
  subFun (partialSums s m) (partialSums s n)

theorem block_value (s : FunSeq D) (n m : Nat) (x : Point D) :
    functionBlock s n m x = block (atPoint s x) n m := rfl

theorem block_single (s : FunSeq D) (n : Nat) : functionBlock s n (n+1) = s (n+1) :=
  funext fun x => recover (atPoint s x) n

theorem partial_join (s : FunSeq D) (n m : Nat) :
    addFun (partialSums s n) (functionBlock s n m) = partialSums s m :=
  funext fun x => block_join (atPoint s x) n m

def UniformBlocks (s : FunSeq D) :=
  ∀ ε : El F, 0 < ε → ∃ N : Nat, ∀ n m, N ≤ n → n < m → ∀ x,
    mag (functionBlock s n m x) < ε

theorem UniformSummable.blocks (h : UniformSummable s) : UniformBlocks s := by
  obtain ⟨_, t⟩ := h
  intro ε e
  obtain ⟨N, k⟩ := t.cauchy ε e
  exact ⟨N, fun n m hn hm => k m n (le_trans hn hm.le) hn⟩

theorem uniform_series_cauchy (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    UniformSummable s ↔ UniformBlocks s := by
  refine ⟨UniformSummable.blocks, fun h => (uniform_cauchy em C).mpr ?_⟩
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  refine ⟨N, fun m n hm hn x => ?_⟩
  rcases Nat.lt_trichotomy n m with t | rfl | t
  · exact k n m hn t x
  · rwa [sub_same, mag_zero]
  · rw [dist_symm]
    exact k m n hm t x

theorem UniformSummable.terms (h : UniformSummable s) : UniformLimit s (constFun D 0) := by
  intro ε e
  obtain ⟨N, k⟩ := h.blocks ε e
  refine ⟨N+1, fun n hn x => ?_⟩
  cases n with
  | zero => exact (Nat.not_succ_le_zero N hn).elim
  | succ n =>
    have t := k n (n+1) (Nat.le_of_succ_le_succ hn) (Nat.lt_succ_self n) x
    rw [block_single] at t
    rwa [constFun, minus_zero]

end

end TratadoAnalisis.Chapter23
