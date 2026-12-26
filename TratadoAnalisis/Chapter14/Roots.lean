import TratadoAnalisis.Chapter14.PowerBounds
import TratadoAnalisis.Chapter14.Comparison

/-! §14.9.2–4. La raíz se obtiene por supremo y unicidad, con índice positivo. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem small_step (h : 0 < x) (k : 0 < y) (z : El F) :
    ∃ d : El F, 0 < d ∧ d < x ∧ z * d < y := by
  have t := radius_zero em C
  have r := t.const_mul z
  rw [times_zero] at r
  obtain ⟨i, u, v⟩ := ((t.below h).and (r.below k)).witness
  exact ⟨_, radius_pos F i, u, v⟩

include em C in
theorem root_exists (h : 0 ≤ x) (n : Nat) :
    ∃! r : El F, 0 ≤ r ∧ powers r (n+1) = x := by
  let P (t : El F) := 0 ≤ t ∧ powers t (n+1) ≤ x
  have p : P 0 := ⟨le_rfl, by rw [power_zero_base]; exact h⟩
  have bound (t : El F) (k : P t) : t ≤ x+1 := by
    rcases comparable 1 t with l | l
    · exact le_trans (le_trans (power_above_one l n) k.2) (add_bound x (pos_one F).le)
    · rw [plus_comm]
      exact le_trans l (add_bound 1 h)
  obtain ⟨r, ub, least⟩ := pos_part_sup C P p bound
  have hr := ub 0 p
  let K := num F (n+1) * powers (r+1) n
  have lo : x ≤ powers r (n+1) := by
    apply le_of_no_lt em
    intro l
    obtain ⟨d, hd, e, t⟩ := small_step em C (pos_one F) ((sub_pos_iff _ _).mpr l) K
    have u := lt_plus r hd
    have v := (power_variation hr u.le (add_le_add_el le_rfl e.le) n).2
    have eq : r+d-r = d := by
      apply plus_cancel (z := r)
      rw [minus_plus, plus_comm]
    rw [eq] at v
    have k := (translate _ _ (-powers r (n+1))).mp (le_trans v t.le)
    exact not_lt_of_ge (ub _ ⟨le_trans hr u.le, k⟩) u
  have hi : powers r (n+1) ≤ x := by
    apply le_of_no_lt em
    intro l
    have pr : 0 < r := by
      apply lt_of_le_of_ne hr
      intro e
      rw [← e, power_zero_base] at l
      exact not_lt_of_ge h l
    obtain ⟨d, hd, e, t⟩ := small_step em C pr ((sub_pos_iff _ _).mpr l) K
    have w := sub_small r hd
    have q := ((sub_pos_iff _ _).mpr e).le
    have v := (power_variation q w.le (add_bound r (pos_one F).le) n).2
    have eq : r - (r-d) = d := by
      apply plus_cancel (z := r-d)
      rw [minus_plus, plus_comm d, minus_plus]
    rw [eq] at v
    have k : x ≤ powers (r-d) (n+1) := by
      have g := le_trans v t.le
      rw [minus_le, plus_comm _ x, plus_comm _ (powers (r-d) _), translate] at g
      exact g
    exact not_lt_of_ge (least _ (fun _ hy => power_reflect em q (le_trans hy.2 k))) w
  refine ⟨r, ⟨hr, le_antisymm hi lo⟩, ?_⟩
  rintro s ⟨hs, he⟩
  rw [← he] at lo hi
  exact le_antisymm (power_reflect em hr lo) (power_reflect em hs hi)

include em C in
theorem root_rule (h : 0 ≤ x) (n : Nat) :
    ∃! v, v ∈ F.S ∧ ∃ r : El F, v = r.val ∧ 0 ≤ r ∧ powers r (n+1) = x := by
  obtain ⟨r, t, u⟩ := root_exists em C h n
  refine ⟨_, ⟨r.mem, r, rfl, t⟩, ?_⟩
  rintro _ ⟨_, s, rfl, k⟩
  exact congrArg El.val (u s k)

/-- El argumento n codifica el índice positivo n+1. -/
def root (h : 0 ≤ x) (n : Nat) : El F := out F _ (root_rule em C h n)

theorem root_spec (h : 0 ≤ x) (n : Nat) :
    0 ≤ root em C h n ∧ powers (root em C h n) (n+1) = x := by
  obtain ⟨r, e, t⟩ := (output_spec (root_rule em C h n)).2
  exact (El.ext (x := root em C h n) (y := r) e).symm ▸ t

theorem root_pos (h : 0 < x) (n : Nat) : 0 < root em C h.le n := by
  obtain ⟨p, e⟩ := root_spec em C h.le n
  apply lt_of_le_of_ne p
  intro z
  rw [← z, power_zero_base] at e
  exact (ne_of_lt h) e

theorem root_mono (h : 0 ≤ x) (k : 0 ≤ y) (l : x ≤ y) (n : Nat) :
    root em C h n ≤ root em C k n := by
  apply power_reflect em (n := n) (root_spec em C k n).1
  rwa [(root_spec em C h n).2, (root_spec em C k n).2]

theorem root_scale (h : 0 ≤ x) (p : 0 ≤ y) (n : Nat) :
    root em C (product_nn h (power_nn p (n+1))) n = root em C h n * y := by
  apply (root_exists em C (product_nn h (power_nn p (n+1))) n).unique
    (root_spec em C _ _)
  refine ⟨product_nn (root_spec em C h n).1 p, ?_⟩
  rw [power_mul, (root_spec em C h n).2]

def roots (a : RealSeq F) : RealSeq F
  | 0 => 0
  | n+1 => root em C (mag_pos (a (n+1))) n

theorem roots_nn (a : RealSeq F) : Nonneg (roots em C a)
  | 0 => le_rfl
  | n+1 => (root_spec em C (mag_pos (a (n+1))) n).1

theorem roots_pow (a : RealSeq F) (n : Nat) :
    powers (roots em C a (n+1)) (n+1) = mag (a (n+1)) :=
  (root_spec em C (mag_pos (a (n+1))) n).2

end

end TratadoAnalisis.Chapter14
