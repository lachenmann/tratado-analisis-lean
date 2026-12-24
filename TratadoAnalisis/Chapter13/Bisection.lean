import TratadoAnalisis.Chapter13.Visits

/-! §13.11.1–3. Bisección de intervalos recurrentes. La regla elige la
izquierda si ambas mitades son recurrentes. Se admite el intervalo degenerado. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.AbsoluteValue
open AbstractCompleteness.Chapter04Intervals

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def Recurrent (a : RealSeq F) (p q : El F) :=
  ∀ N : Nat, ∃ n, N ≤ n ∧ p ≤ a n ∧ a n ≤ q

theorem recurrent_iff : Recurrent a x y ↔ ∀ N : Nat, ∃ i : ZFSet.{u}, i ∈ segment N ∧
    i ∈ indices (fun n => (a n).val ∈ closedInterval F.S F.ord x.val y.val) := by
  constructor
  · intro h N
    obtain ⟨n, k, t⟩ := h N
    exact ⟨_, (mem_segment n N).mpr k, (mem_indices _ n).mpr
      (ZFSet.mem_sep.mpr ⟨(a n).mem, t⟩)⟩
  · intro h N
    obtain ⟨i, hi, t⟩ := h N
    obtain ⟨n, rfl⟩ := Naturals.ArithmeticBridge.exists_natEncode_eq_of_mem (ZFSet.mem_sep.mp hi).1
    exact ⟨n, (mem_segment _ _).mp hi, (ZFSet.mem_sep.mp ((mem_indices _ _).mp t)).2⟩

theorem Recurrent.ordered (h : Recurrent a x y) : x ≤ y := by
  obtain ⟨_, _, l, r⟩ := h 0
  exact le_trans l r

def midpoint (x y : El F) := half (x + y)

theorem half_pair (x : El F) : half (x + x) = x :=
  (plus_times x x (halfUnit F)).trans (twice_half x)

theorem midpoint_bounds (h : x ≤ y) : x ≤ midpoint x y ∧ midpoint x y ≤ y := by
  have l := (scale _ _ (halfUnit_pos F)).mpr (add_le_add_el (le_refl x) h)
  have r := (scale _ _ (halfUnit_pos F)).mpr (add_le_add_el h (le_refl y))
  exact ⟨le_trans (le_of_eq (half_pair x).symm) l, le_trans r (le_of_eq (half_pair y))⟩

theorem halves (x y : El F) :
    midpoint x y - x = halfUnit F * (y - x) ∧ y - midpoint x y = halfUnit F * (y - x) := by
  let m := midpoint x y
  have d : m + m = y + x := (twice_half _).trans (plus_comm x y)
  have e : m - x = y - m := le_antisymm
    ((minus_le _ _ _ _).mpr (le_of_eq d)) ((minus_le _ _ _ _).mpr (le_of_eq d.symm))
  have t : y - m = halfUnit F * (y - x) := by
    rw [times_comm, ← sub_chain y m x, e]
    exact (half_pair _).symm
  exact ⟨e.trans t, t⟩

variable (em : ∀ p : Prop, p ∨ ¬p)

include em in
theorem right_recurrent (h : Recurrent a x y) (k : ¬ Recurrent a x (midpoint x y)) :
    Recurrent a (midpoint x y) y := by
  intro N
  rcases em (∃ n, N ≤ n ∧ midpoint x y ≤ a n ∧ a n ≤ y) with t | t
  · exact t
  exfalso
  apply k
  intro M
  obtain ⟨i, hi, l, r⟩ := h (N + M)
  exact ⟨i, by omega, l, (comparable (a i) _).resolve_right fun q => t ⟨i, by omega, q, r⟩⟩

include em in
theorem recurrent_half (h : Recurrent a x y) :
    Recurrent a x (midpoint x y) ∨ Recurrent a (midpoint x y) y :=
  (em _).imp_right (right_recurrent em h)

/- Una disyunción lógica basta para separar el único extremo en el portador. -/
include em in
private theorem branch_rule (P : Prop) (x y : El F) :
    ∃! v, v ∈ F.S ∧ ((P ∧ v = x.val) ∨ (¬ P ∧ v = y.val)) := by
  rcases em P with h | h
  · exact ⟨_, ⟨x.mem, Or.inl ⟨h, rfl⟩⟩, fun _ t =>
      ((t.2).resolve_right (fun k => k.1 h)).2⟩
  · exact ⟨_, ⟨y.mem, Or.inr ⟨h, rfl⟩⟩, fun _ t =>
      ((t.2).resolve_left (fun k => h k.1)).2⟩

private def branch (P : Prop) (x y : El F) := out F _ (branch_rule em P x y)

private theorem branch_left {P : Prop} (h : P) (x y : El F) : branch em P x y = x :=
  El.ext (((output_spec (branch_rule em P x y)).2.resolve_right fun k => k.1 h).2)

private theorem branch_right {P : Prop} (h : ¬ P) (x y : El F) : branch em P x y = y :=
  El.ext (((output_spec (branch_rule em P x y)).2.resolve_left fun k => h k.1).2)

def bisect (a : RealSeq F) (s : El F × El F) : El F × El F :=
  let m := midpoint s.1 s.2
  let P := Recurrent a s.1 m
  (branch em P s.1 m, branch em P m s.2)

theorem bisect_left (h : Recurrent a x (midpoint x y)) :
    bisect em a (x,y) = (x, midpoint x y) :=
  Prod.ext (branch_left em h _ _) (branch_left em h _ _)

theorem bisect_right (h : ¬ Recurrent a x (midpoint x y)) :
    bisect em a (x,y) = (midpoint x y, y) :=
  Prod.ext (branch_right em h _ _) (branch_right em h _ _)

theorem bisect_spec (h : Recurrent a x y) :
    let s := bisect em a (x,y)
    Recurrent a s.1 s.2 ∧ x ≤ s.1 ∧ s.2 ≤ y ∧ s.2 - s.1 = halfUnit F * (y - x) := by
  obtain ⟨l,r⟩ := midpoint_bounds h.ordered
  rcases em (Recurrent a x (midpoint x y)) with k | k
  · rw [bisect_left em k]
    exact ⟨k, le_rfl, r, (halves x y).1⟩
  · rw [bisect_right em k]
    exact ⟨right_recurrent em h k, l, le_rfl, (halves x y).2⟩

def boxes (a : RealSeq F) (M : El F) : Nat → El F × El F
  | 0 => (-M, M)
  | n+1 => bisect em a (boxes a M n)

def leftEnd (a : RealSeq F) (M : El F) : RealSeq F := fun n => (boxes em a M n).1
def rightEnd (a : RealSeq F) (M : El F) : RealSeq F := fun n => (boxes em a M n).2

def Bisects (a : RealSeq F) (M : El F) (s : RealSeq F × RealSeq F) : Prop :=
  (s.1 0, s.2 0) = (-M, M) ∧
    ∀ n, (s.1 (n+1), s.2 (n+1)) = bisect em a (s.1 n, s.2 n)

theorem bisection_unique (a : RealSeq F) (M : El F) : ∃! s, Bisects em a M s := by
  refine ⟨(leftEnd em a M, rightEnd em a M), ⟨rfl, fun _ => rfl⟩, fun s hs => ?_⟩
  have e (n : Nat) : (s.1 n, s.2 n) = boxes em a M n := by
    induction n with
    | zero => exact hs.1
    | succ k ih => rw [hs.2, ih, boxes]
  exact Prod.ext (funext fun n => congrArg Prod.fst (e n))
    (funext fun n => congrArg Prod.snd (e n))

variable {M : El F}

theorem boxes_recurrent (h : ∀ n, mag (a n) ≤ M) (k : Nat) :
    Recurrent a (leftEnd em a M k) (rightEnd em a M k) := by
  induction k with
  | zero => exact fun N => ⟨N, le_rfl, (mag_le _ _).mp (h N)⟩
  | succ k ih => exact (bisect_spec em ih).1

theorem boxes_step (h : ∀ n, mag (a n) ≤ M) (k : Nat) :
    leftEnd em a M k ≤ leftEnd em a M (k+1) ∧ rightEnd em a M (k+1) ≤ rightEnd em a M k ∧
    rightEnd em a M (k+1) - leftEnd em a M (k+1) =
      halfUnit F * (rightEnd em a M k - leftEnd em a M k) :=
  (bisect_spec em (boxes_recurrent em h k)).2

theorem boxes_nested (h : ∀ n, mag (a n) ≤ M) (k : Nat) :
    closedInterval F.S F.ord (leftEnd em a M (k+1)).val (rightEnd em a M (k+1)).val ⊆
      closedInterval F.S F.ord (leftEnd em a M k).val (rightEnd em a M k).val := by
  intro v hv
  obtain ⟨hv, l, r⟩ := ZFSet.mem_sep.mp hv
  let z : El F := ⟨v, hv⟩
  have t := boxes_step em h k
  exact ZFSet.mem_sep.mpr ⟨hv, le_trans t.1 (show _ ≤ z from l),
    le_trans (show z ≤ _ from r) t.2.1⟩

end

end TratadoAnalisis.Chapter13
