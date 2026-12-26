import TratadoAnalisis.Chapter13.RealSequences

/-! §§14.1–14.2. Sumas parciales, bloques y criterio de Cauchy. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

/-- El operador sobre triples se obtiene por separación en el producto de espacios. -/
def onSequences (T : RealSeq F → RealSeq F) :=
  functionOfRelation (sequences F) (sequences F) (fun g k =>
    ∃ a, g = graph a ∧ k = graph (T a))

theorem operator_function (T : RealSeq F → RealSeq F) :
    IsFunctionTriple (sequences F) (sequences F) (onSequences T) := by
  apply TA_PRO_00014_mem_functionSpace_iff.mp
  apply functionOfRelation_mem
  intro g hg
  let s := evaluate (F := F) hg
  have e : graph s = g := graph_evaluate hg
  refine ⟨_, ⟨graph_mem (T s), s, e.symm, rfl⟩, ?_⟩
  rintro _ ⟨_, t, h, rfl⟩
  rw [graph_injective (h.symm.trans e.symm)]

theorem operator_value (T : RealSeq F → RealSeq F) (a : RealSeq F) :
    FunctionValue (sequences F) (sequences F) (onSequences T) (graph a) (graph (T a)) :=
  functionOfRelation_value_iff.mpr ⟨graph_mem _, graph_mem _, a, rfl, rfl⟩

/-- La suma parcial de índice n incluye a₀ y aₙ. -/
def sums (a : RealSeq F) : RealSeq F
  | 0 => a 0
  | n+1 => sums a n + a (n+1)

theorem sums_zero (a : RealSeq F) : sums a 0 = a 0 := rfl
theorem sums_step (a : RealSeq F) (n : Nat) : sums a (n+1) = sums a n + a (n+1) := rfl

theorem sums_unique (h : b 0 = a 0) (k : ∀ n, b (n+1) = b n + a (n+1)) :
    b = sums a := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [k, ih, sums_step]

def block (a : RealSeq F) (n m : Nat) := sums a m - sums a n

theorem recover (a : RealSeq F) (n : Nat) : block a n (n+1) = a (n+1) := by
  apply plus_cancel (z := sums a n)
  unfold block
  rw [minus_plus, sums_step, plus_comm]

theorem sums_injective (h : sums a = sums b) : a = b := by
  funext n
  cases n with
  | zero => exact congrFun h 0
  | succ n =>
    rw [← recover a n, ← recover b n]
    unfold block
    rw [h]

def SumsTo (a : RealSeq F) (x : El F) := sums a ⟶ᵣ x
def Summable (a : RealSeq F) := Converges (sums a)
def Diverges (a : RealSeq F) := ¬ Summable a

def convergentSeries (F : OrderedFieldData.{u}) :=
  ZFSet.sep (fun g => ∃ a : RealSeq F, g = graph a ∧ Summable a) (sequences F)

theorem mem_convergent : graph a ∈ convergentSeries F ↔ Summable a := by
  refine ⟨fun h => ?_, fun h => ZFSet.mem_sep.mpr ⟨graph_mem a, a, rfl, h⟩⟩
  obtain ⟨b, e, hb⟩ := (ZFSet.mem_sep.mp h).2
  exact graph_injective e ▸ hb

variable (em : ∀ p : Prop, p ∨ ¬p)

def total (h : Summable a) : El F := limit em h
theorem total_iff (h : Summable a) : total em h = x ↔ SumsTo a x := limit_eq_iff em h
theorem sums_total (h : Summable a) : SumsTo a (total em h) := tends_limit em h

theorem stable {N : Nat} (h : ∀ n, N < n → a n = 0) (m : Nat) (k : N ≤ m) :
    sums a m = sums a N := by
  induction m, k using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [sums_step, h _ (Nat.succ_le_succ hm), plus_zero, ih]

theorem finite_sum {N : Nat} (h : ∀ n, N < n → a n = 0) : SumsTo a (sums a N) :=
  (tends_constant _).congr ⟨N, fun m k => (stable h m k).symm⟩

theorem block_same (a : RealSeq F) (n : Nat) : block a n n = 0 := sub_same _
theorem block_step (a : RealSeq F) (n m : Nat) :
    block a n (m+1) = block a n m + a (m+1) := by
  unfold block
  rw [sums_step]
  exact plus_swap _ _ _

theorem block_join (a : RealSeq F) (n m : Nat) : sums a n + block a n m = sums a m := by
  rw [plus_comm, block, minus_plus]

theorem block_split (a : RealSeq F) (n r m : Nat) :
    block a n m = block a n r + block a r m := by
  unfold block
  rw [plus_comm, sub_chain]

def SmallBlocks (a : RealSeq F) :=
  ∀ ε : El F, 0 < ε → ∃ N : Nat, ∀ n m, N ≤ n → n < m → mag (block a n m) < ε

theorem small_blocks (h : Summable a) : SmallBlocks a := by
  obtain ⟨_, t⟩ := h
  intro ε e
  obtain ⟨N, k⟩ := t.cauchy ε e
  exact ⟨N, fun n m hn hm => k m n (le_trans hn hm.le) hn⟩

variable (C : Complete F)
include em C in
theorem series_cauchy : Summable a ↔ SmallBlocks a := by
  refine ⟨small_blocks, fun h => (cauchy_iff em C).mpr ?_⟩
  intro ε e
  obtain ⟨N, k⟩ := h ε e
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases Nat.lt_trichotomy n m with t | rfl | t
  · exact k n m hn t
  · rwa [sub_same, mag_of_nonneg le_rfl]
  · rw [← opp_diff, mag_neg]
    exact k m n hm t

theorem terms_zero (h : Summable a) : a ⟶ᵣ 0 := by
  intro ε e
  obtain ⟨N, k⟩ := small_blocks h ε e
  refine ⟨N+1, fun n hn => ?_⟩
  cases n with
  | zero => exact (Nat.not_succ_le_zero N hn).elim
  | succ n =>
    have t := k n (n+1) (Nat.le_of_succ_le_succ hn) (Nat.lt_succ_self n)
    rwa [recover, ← minus_zero (a (n+1))] at t

theorem divergence (h : ¬ a ⟶ᵣ 0) : Diverges a := fun k => h (terms_zero k)

include em in
theorem nonzero_limit (h : a ⟶ᵣ x) (e : x ≠ 0) : Diverges a :=
  divergence fun k => e (limit_unique em h k)

end

end TratadoAnalisis.Chapter14
