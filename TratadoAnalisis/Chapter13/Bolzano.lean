import TratadoAnalisis.Chapter13.Bisection

/-! §13.11.4–6. El punto común viene del principio de intersección de §4.7.
La recurrencia y la anchura nula dan visitas tardías a ese punto. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Foundations.FunctionImage Foundations.FunctionComposition
open AbstractCompleteness.Equivalences

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

theorem rising_steps (h : ∀ n, a n ≤ a (n+1)) : Rising a := by
  intro i j k
  induction j, k using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (h j)

theorem falling_steps (h : ∀ n, a (n+1) ≤ a n) : Falling a := by
  intro i j k
  induction j, k using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (h j) ih

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem halving_zero (h : ∀ n, 0 ≤ a n) (k : ∀ n, a (n+1) = halfUnit F * a n) :
    a ⟶ᵣ 0 := by
  have pair (v : El F) : halfUnit F * v + halfUnit F * v = v := by
    rw [← plus_times, unit_split, times_comm, times_one]
  have f : Falling a := by
    apply falling_steps
    intro n
    have t := (translate _ _ (a (n+1))).mpr (h (n+1))
    rw [zero_plus, k, pair] at t
    rw [k]
    exact t
  let l := lower em C (a := a) ⟨0, h⟩ 0
  have t : a ⟶ᵣ l := falling_limit em C f ⟨0, h⟩
  have e : tail a 1 = constant (halfUnit F) * a := by
    funext n
    change a (1+n) = halfUnit F * a n
    rw [Nat.add_comm, k]
  have s := (tail_subsequence a 1).tends t
  rw [e] at s
  have eq := limit_unique em s (t.const_mul (halfUnit F))
  have p := pair l
  rw [← eq] at p
  have z : l = 0 := plus_cancel (p.trans (zero_plus l).symm)
  exact z ▸ t

variable {M : El F}

include C in
theorem boxes_width_zero (h : ∀ n, mag (a n) ≤ M) :
    rightEnd em a M - leftEnd em a M ⟶ᵣ 0 :=
  halving_zero em C (fun n => (sub_nonneg_iff _ _).mpr (boxes_recurrent em h n).ordered)
    (fun n => (boxes_step em h n).2.2)

theorem boxes_cross (h : ∀ n, mag (a n) ≤ M) (i j : Nat) :
    leftEnd em a M i ≤ rightEnd em a M j := by
  have l : Rising (leftEnd em a M) := rising_steps fun n => (boxes_step em h n).1
  have r : Falling (rightEnd em a M) := falling_steps fun n => (boxes_step em h n).2.1
  rcases Nat.le_total i j with k | k
  · exact le_trans (l k) (boxes_recurrent em h j).ordered
  · exact le_trans (boxes_recurrent em h i).ordered (r k)

include em C in
theorem interval_point (h : ∀ i j, a i ≤ b j) :
    ∃ x, ∀ n, a n ≤ x ∧ x ≤ b n := by
  obtain ⟨G, eg, hg⟩ := graph_function a
  obtain ⟨H, eh, hh⟩ := graph_function b
  have cross : CrossOrdered omegaTA G H F.ord := by
    intro i j v w hi hj hv hw
    obtain ⟨n, rfl⟩ := exists_natEncode_eq_of_mem hi
    obtain ⟨m, rfl⟩ := exists_natEncode_eq_of_mem hj
    have ev := functionValue_unique (graph_mem a) hi ((functionValue_iff_graph eg).mpr hv) (term a n)
    have ew := functionValue_unique (graph_mem b) hj ((functionValue_iff_graph eh).mpr hw) (term b m)
    rw [ev, ew]
    exact h n m
  have t := (TA_THM_00039_supremum_iff_intersection_positive F.S F.ord).mp
    ((supremum_iff_positive em F.S F.ord).mp C.2)
  obtain ⟨v, hv, k⟩ := t _ _ _ ⟨_, natEncode_mem_omegaTA 0⟩ hg hh cross
  exact ⟨⟨v, hv⟩, fun n => k _ _ _ (natEncode_mem_omegaTA n)
    ((functionValue_iff_graph eg).mp (term a n)) ((functionValue_iff_graph eh).mp (term b n))⟩

theorem interval_error {p q : El F} (u : p ≤ x ∧ x ≤ q) (v : p ≤ y ∧ y ≤ q) :
    mag (x - y) ≤ q - p := by
  rw [mag_le, opp_diff, minus_le, minus_le]
  exact ⟨add_le_add_el u.1 v.2, add_le_add_el u.2 v.1⟩

include C in
theorem boxes_unique_point (h : ∀ n, mag (a n) ≤ M) :
    ∃! x, ∀ n, leftEnd em a M n ≤ x ∧ x ≤ rightEnd em a M n := by
  obtain ⟨x, hx⟩ := interval_point em C (boxes_cross em h)
  refine ⟨x, hx, fun y hy => ?_⟩
  have t : constant (y - x) ⟶ᵣ 0 := squeeze_mag (boxes_width_zero em C h)
    (Eventual.all fun n => interval_error (hy n) (hx n))
  have e := limit_unique em (tends_constant (y - x)) t
  have l := minus_plus y x
  rw [e, zero_plus] at l
  exact l.symm

include C in
theorem boxes_cluster (h : ∀ n, mag (a n) ≤ M)
    (p : ∀ n, leftEnd em a M n ≤ x ∧ x ≤ rightEnd em a M n) : Cluster a x := by
  apply (cluster_iff_visits em C).mpr
  intro ε e N
  obtain ⟨k, t⟩ := ((boxes_width_zero em C h).below e).witness
  obtain ⟨n, hn, b⟩ := boxes_recurrent em h k N
  exact ⟨n, hn, lt_of_le_of_lt (interval_error b (p k)) t⟩

include em C in
theorem bolzano_bound (h : ∀ n, mag (a n) ≤ M) :
    ∃ (φ : Selector.{u}) (x : El F), -M ≤ x ∧ x ≤ M ∧ extract a φ ⟶ᵣ x := by
  obtain ⟨x, hx, _⟩ := boxes_unique_point em C h
  obtain ⟨φ, t⟩ := boxes_cluster em C h hx
  exact ⟨φ, x, (hx 0).1, (hx 0).2, t⟩

include em C in
theorem bolzano_weierstrass (h : Bounded a) :
    ∃ (φ : Selector.{u}) (x : El F), extract a φ ⟶ᵣ x := by
  obtain ⟨_, _, b⟩ := bounded_iff.mp h
  obtain ⟨φ, x, _, _, t⟩ := bolzano_bound em C b
  exact ⟨φ, x, t⟩

include em C in
theorem limitPoints_nonempty (h : Bounded a) : limitPoints a ≠ ∅ := by
  obtain ⟨φ, x, t⟩ := bolzano_weierstrass em C h
  have k : x.val ∈ limitPoints a := mem_limitPoints.mpr ⟨φ, t⟩
  intro e
  exact ZFSet.notMem_empty _ (e ▸ k)

end

end TratadoAnalisis.Chapter13
