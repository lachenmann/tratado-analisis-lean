import TratadoAnalisis.Chapter13.Extrema

/-! §13.7 y §13.8.5. Monotonía en sentido amplio y encajamiento de las colas. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def Rising (a : RealSeq F) := ∀ ⦃i j : Nat⦄, i ≤ j → a i ≤ a j
def Falling (a : RealSeq F) := ∀ ⦃i j : Nat⦄, i ≤ j → a j ≤ a i
def MonotoneSeq (a : RealSeq F) := Rising a ∨ Falling a

theorem constant_monotone (x : El F) : Rising (constant x) ∧ Falling (constant x) :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

theorem Rising.bounded (h : Rising a) : Bounded a ↔ UpperBounded a :=
  ⟨And.left, fun k => ⟨k, a 0, fun n => h (Nat.zero_le n)⟩⟩

theorem Falling.bounded (h : Falling a) : Bounded a ↔ LowerBounded a :=
  ⟨And.right, fun k => ⟨⟨a 0, fun n => h (Nat.zero_le n)⟩, k⟩⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
theorem rising_limit (h : Rising a) (hu : UpperBounded a) : a ⟶ᵣ upper C hu 0 := by
  apply tends_between.mpr
  intro ε e
  obtain ⟨N, _, t⟩ := approach_upper em C hu (sub_small (upper C hu 0) e)
  exact ⟨N, fun n k => ⟨lt_of_lt_of_le t (h k),
    lt_of_le_of_lt (le_upper C hu (Nat.zero_le n)) (lt_plus _ e)⟩⟩

theorem falling_limit (h : Falling a) (hl : LowerBounded a) : a ⟶ᵣ lower em C hl 0 := by
  apply tends_between.mpr
  intro ε e
  obtain ⟨N, _, t⟩ := approach_lower em C hl (lt_plus (lower em C hl 0) e)
  exact ⟨N, fun n k => ⟨lt_of_lt_of_le (sub_small _ e) (lower_le em C hl (Nat.zero_le n)),
    lt_of_le_of_lt (h k) t⟩⟩

include em C in
theorem monotone_iff (h : MonotoneSeq a) : Converges a ↔ Bounded a := by
  refine ⟨fun ⟨_, k⟩ => k.bounded, fun k => ?_⟩
  rcases h with l | r
  · exact ⟨_, rising_limit em C l k.1⟩
  · exact ⟨_, falling_limit em C r k.2⟩

theorem rising_lower (hl : LowerBounded a) : Rising (lower em C hl) :=
  fun _ _ h => le_lower em C hl fun _ k => lower_le em C hl (le_trans h k)

theorem falling_upper (hu : UpperBounded a) : Falling (upper C hu) :=
  fun _ _ h => upper_le C hu fun _ k => le_upper C hu (le_trans h k)

theorem enclose (h : Bounded a) (n : Nat) :
    lower em C h.2 n ≤ a n ∧ a n ≤ upper C h.1 n :=
  ⟨lower_le em C _ le_rfl, le_upper C _ le_rfl⟩

theorem bounds_envelopes (h : Bounded a) (l : ∀ n, x ≤ a n) (r : ∀ n, a n ≤ y) (n : Nat) :
    x ≤ lower em C h.2 n ∧ lower em C h.2 n ≤ upper C h.1 n ∧ upper C h.1 n ≤ y :=
  ⟨le_lower em C _ fun i _ => l i, le_trans (enclose em C h n).1 (enclose em C h n).2,
    upper_le C _ fun i _ => r i⟩

theorem lower_bounded (h : Bounded a) : UpperBounded (lower em C h.2) := by
  obtain ⟨u, hu⟩ := h.1
  exact ⟨u, fun n => le_trans (enclose em C h n).1 (hu n)⟩

theorem upper_bounded (h : Bounded a) : LowerBounded (upper C h.1) := by
  obtain ⟨l, hl⟩ := h.2
  exact ⟨l, fun n => le_trans (hl n) (le_upper C h.1 le_rfl)⟩

/-- Las fórmulas exteriores de §13.12.2 usan el recorrido completo. -/
def limInf (h : Bounded a) : El F := upper C (lower_bounded em C h) 0
def limSup (h : Bounded a) : El F := lower em C (upper_bounded C h) 0

theorem tends_lower (h : Bounded a) : lower em C h.2 ⟶ᵣ limInf em C h :=
  rising_limit em C (rising_lower em C h.2) (lower_bounded em C h)

theorem tends_upper (h : Bounded a) : upper C h.1 ⟶ᵣ limSup em C h :=
  falling_limit em C (falling_upper C h.1) (upper_bounded C h)

theorem envelope_limits (h : Bounded a) :
    (∃! x, lower em C h.2 ⟶ᵣ x) ∧ (∃! y, upper C h.1 ⟶ᵣ y) ∧
    IsSupremum F.S (tailSet (lower em C h.2) 0) F.ord (limInf em C h).val ∧
    IsInfimum F.S (tailSet (upper C h.1) 0) F.ord (limSup em C h).val :=
  ⟨limit_existsUnique em ⟨_, tends_lower em C h⟩, limit_existsUnique em ⟨_, tends_upper em C h⟩,
    upper_spec C _ _, lower_spec em C _ _⟩

theorem tends_of_extremes (h : Bounded a) (e : limInf em C h = limSup em C h) :
    a ⟶ᵣ limInf em C h := by
  have t := tends_upper em C h
  rw [← e] at t
  exact squeeze (tends_lower em C h) t (Eventual.all fun n => (enclose em C h n).1)
    (Eventual.all fun n => (enclose em C h n).2)

end

end TratadoAnalisis.Chapter13
