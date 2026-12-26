import TratadoAnalisis.Chapter15.Enumerated

/-! §15.8.10. Una sucesión de tercios cerrados evita todos los términos de una lista. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

theorem three_pos (F : OrderedFieldData.{u}) : (0 : El F) < 1 + 1 + 1 :=
  lt_trans (two_pos F) (lt_plus _ (pos_one F))

def third (x : El F) := x * recip (1 + 1 + 1 : El F) (ne_of_gt (three_pos F))

theorem thirds (h : x < y) :
    let d := third (y-x)
    x < x + d ∧ x + d < y - d ∧ y - d < y := by
  intro d
  have p : 0 < d := mul_pos_el ((sub_pos_iff _ _).mpr h) (recip_pos (three_pos F))
  have t : d * (1+1+1) = y-x := div_cancel _ _
  rw [times_plus, times_plus, times_one] at t
  have e : x + d + d + d = y := by
    rw [plus_assoc (x+d), plus_assoc x, ← plus_assoc d, t, plus_comm, minus_plus]
  have k : x + d + d = y - d := plus_cancel (e.trans (minus_plus y d).symm)
  exact ⟨lt_plus _ p, lt_of_lt_of_eq (lt_plus _ p) k, sub_small _ p⟩

variable (em : ∀ p : Prop, p ∨ ¬p)

include em in
private theorem alternative_unique (P : Prop) (x y : El F) :
    ∃! v, v ∈ F.S ∧ ((P ∧ v = x.val) ∨ (¬P ∧ v = y.val)) := by
  rcases em P with h | h
  · exact ⟨_, ⟨x.mem, Or.inl ⟨h, rfl⟩⟩, fun _ k => (k.2.resolve_right fun a => a.1 h).2⟩
  · exact ⟨_, ⟨y.mem, Or.inr ⟨h, rfl⟩⟩, fun _ k => (k.2.resolve_left fun a => h a.1).2⟩

private def alternative (P : Prop) (x y : El F) := out F _ (alternative_unique em P x y)

/-- Si el término pertenece al tercio izquierdo se retiene el derecho.
En todos los demás casos se retiene el izquierdo. -/
def avoid (z : El F) (s : El F × El F) : El F × El F :=
  let d := third (s.2 - s.1)
  let P := z ∈ closedSegment s.1 (s.1 + d)
  (alternative em P (s.2 - d) s.1, alternative em P s.2 (s.1 + d))

theorem avoid_spec (h : x < y) (z : El F) :
    let t := avoid em z (x,y)
    x ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ y ∧ z ∉ closedSegment t.1 t.2 := by
  let d := third (y-x)
  let P := z ∈ closedSegment x (x + d)
  obtain ⟨l, m, r⟩ := thirds h
  rcases em P with k | k
  · have a (v w : El F) : alternative em P v w = v :=
      El.ext (((output_spec (alternative_unique em P v w)).2.resolve_right fun t => t.1 k).2)
    have e : avoid em z (x,y) = (y-d, y) := Prod.ext (a _ _) (a _ _)
    rw [e]
    exact ⟨(lt_trans l m).le, r, le_rfl, fun b => not_lt_of_ge (le_trans b.1 k.2) m⟩
  · have a (v w : El F) : alternative em P v w = w :=
      El.ext (((output_spec (alternative_unique em P v w)).2.resolve_left fun t => k t.1).2)
    have e : avoid em z (x,y) = (x, x+d) := Prod.ext (a _ _) (a _ _)
    rw [e]
    exact ⟨le_rfl, l, (lt_trans m r).le, k⟩

def nested (a : RealSeq F) : Nat → El F × El F
  | 0 => (0, 1)
  | n+1 => avoid em (a n) (nested a n)

theorem nested_nontrivial (a : RealSeq F) (n : Nat) :
    (nested em a n).1 < (nested em a n).2 := by
  induction n with
  | zero => exact pos_one F
  | succ n ih => exact (avoid_spec em ih (a n)).2.1

theorem nested_step (a : RealSeq F) (n : Nat) :
    (nested em a n).1 ≤ (nested em a (n+1)).1 ∧
    (nested em a (n+1)).2 ≤ (nested em a n).2 ∧
    a n ∉ closedSegment (nested em a (n+1)).1 (nested em a (n+1)).2 := by
  have t := avoid_spec em (nested_nontrivial em a n) (a n)
  exact ⟨t.1, t.2.2⟩

variable (C : Complete F)
include em C

theorem missing_real (a : RealSeq F) : ∃ x, ∀ n, a n ≠ x := by
  let l : RealSeq F := fun n => (nested em a n).1
  let r : RealSeq F := fun n => (nested em a n).2
  have u : Rising l := rising_steps fun n => (nested_step em a n).1
  have v : Falling r := falling_steps fun n => (nested_step em a n).2.1
  have k (i j : Nat) : l i ≤ r j := by
    rcases Nat.le_total i j with h | h
    · exact le_trans (u h) (nested_nontrivial em a j).le
    · exact le_trans (nested_nontrivial em a i).le (v h)
  obtain ⟨x, hx⟩ := interval_point em C k
  exact ⟨x, fun n e => (nested_step em a n).2.2 (e.symm ▸ hx (n+1))⟩

theorem no_surjection (a : RealSeq F) : ¬ Function.Surjective a := by
  intro h
  obtain ⟨x, k⟩ := missing_real em C a
  obtain ⟨n, e⟩ := h x
  exact k n e

theorem no_two_enumerations {e f : RealSeq F} (h : Enumerates e A) (k : Enumerates f Aᶜ) :
    False := by
  let a : RealSeq F := fun n => if n % 2 = 0 then e (n/2) else f (n/2)
  apply no_surjection em C a
  intro x
  rcases em (x ∈ A) with p | p
  · obtain ⟨n, rfl⟩ := (h x).mp p
    refine ⟨2*n, ?_⟩
    unfold a
    rw [if_pos (by omega), show 2*n / 2 = n by omega]
  · obtain ⟨n, rfl⟩ := (k x).mp p
    refine ⟨2*n+1, ?_⟩
    unfold a
    rw [if_neg (by omega), show (2*n+1) / 2 = n by omega]

end

end TratadoAnalisis.Chapter15
