import TratadoAnalisis.Chapter20.Remainder

/-! §20.7.4. Intervalos consecutivos de extremos 1/(n+1) y montículos polinómicos. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {n m : Nat}

abbrev Band (F : OrderedFieldData.{u}) := closedSegment (-1 : El F) 1

theorem band_acc (p : Point (Band F)) : p.val ∈ derived (Band F) := by
  rcases comparable p.val 0 with k | k
  · have h := lt_of_le_of_lt k (pos_one F)
    exact derived_mono (right_sub _ _) (derived_mono
      (show rightDomain (closedSegment p.val 1) p.val ⊆ rightDomain (Band F) p.val from
        fun _ t => ⟨⟨le_trans p.property.1 t.1.1, t.1.2⟩, t.2⟩) (right_acc h))
  · have h := lt_of_lt_of_le (neg_one_lt_zero F) k
    exact derived_mono (left_sub _ _) (derived_mono
      (show leftDomain (closedSegment (-1) p.val) p.val ⊆ leftDomain (Band F) p.val from
        fun _ t => ⟨⟨t.1.1, le_trans t.1.2 p.property.2⟩, t.2⟩) (left_acc h))

def meshWidth (F : OrderedFieldData.{u}) (n : Nat) := radius F n - radius F (n+1)

def cell (F : OrderedFieldData.{u}) (n : Nat) :=
  closedSegment (radius F (n+1)) (radius F n)

theorem mesh_start (F : OrderedFieldData.{u}) : radius F 0 = 1 := by
  have t : radius F 0 * num F 1 = 1 := inv_times _
  rwa [num_one, times_one] at t

theorem mesh_factor (F : OrderedFieldData.{u}) (n : Nat) :
    meshWidth F n = radius F n * radius F (n+1) := by
  have t (k : Nat) : radius F k * num F (k+1) = 1 := inv_times _
  apply times_cancel (ne_of_gt (numeral_pos F (n+1)))
  unfold meshWidth
  rw [minus_times, t, times_assoc, t, times_one, num_add F (n+1) 1,
    times_plus, t, num_one, times_one, plus_comm, show ∀ x : El F, x + 1 - 1 = x from fun x => by
      apply plus_cancel (z := 1)
      rw [minus_plus]]

theorem mesh_pos (F : OrderedFieldData.{u}) (n : Nat) : 0 < meshWidth F n := by
  rw [mesh_factor]
  exact mul_pos_el (radius_pos _ _) (radius_pos _ _)

theorem mesh_step (F : OrderedFieldData.{u}) (n : Nat) : radius F (n+1) < radius F n :=
  (sub_pos_iff _ _).mp (mesh_pos F n)

theorem mesh_anti (F : OrderedFieldData.{u}) (h : n ≤ m) : radius F m ≤ radius F n := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact le_trans (mesh_step F _).le ih

theorem mesh_top (F : OrderedFieldData.{u}) (n : Nat) : radius F n ≤ 1 :=
  le_trans (mesh_anti F (Nat.zero_le n)) (le_of_eq (mesh_start F))

theorem cell_sub (F : OrderedFieldData.{u}) (n : Nat) : cell F n ⊆ Band F :=
  fun _ t => ⟨le_trans (le_trans (neg_one_lt_zero F).le (radius_pos F (n+1)).le) t.1,
    le_trans t.2 (mesh_top _ _)⟩

def cellCoord (n : Nat) (x : El F) :=
  (x - radius F (n+1)) * recip _ (ne_of_gt (mesh_pos F n))

def hump (t : El F) := t * (1-t)

def branch (F : OrderedFieldData.{u}) (n : Nat) : RFun (Band F) :=
  fun p => meshWidth F n * (hump (cellCoord n p.val) * hump (cellCoord n p.val))

theorem coord_spec (n : Nat) (x : El F) :
    cellCoord n x * meshWidth F n = x - radius F (n+1) := div_cancel _ _

theorem coord_left (F : OrderedFieldData.{u}) (n : Nat) :
    cellCoord n (radius F (n+1)) = 0 := by
  rw [cellCoord, sub_same, zero_times]

theorem coord_right (F : OrderedFieldData.{u}) (n : Nat) :
    cellCoord n (radius F n) = 1 := times_recip (ne_of_gt (mesh_pos _ _))

theorem coord_bounds (h : a ∈ cell F n) : 0 ≤ cellCoord n a ∧ cellCoord n a ≤ 1 := by
  have t := mesh_pos F n
  rw [← Chapter12.scale 0 _ t, ← Chapter12.scale (cellCoord n a) 1 t,
    zero_times, one_times, coord_spec, sub_nonneg_iff]
  exact ⟨h.1, (translate _ _ (-(radius F (n+1)))).mpr h.2⟩

theorem hump_zero (h : a = 0 ∨ a = 1) : hump a = 0 := by
  rcases h with rfl | rfl
  · exact zero_times _
  · rw [hump, sub_same, times_zero]

theorem branch_zero {p : Point (Band F)}
    (h : p.val = radius F (n+1) ∨ p.val = radius F n) : branch F n p = 0 := by
  have z : hump (cellCoord n p.val) = 0 :=
    hump_zero (h.imp (fun e => by rw [e, coord_left]) (fun e => by rw [e, coord_right]))
  rw [branch, z, zero_times, times_zero]

theorem product_unit (t : 0 ≤ a ∧ a ≤ 1) (s : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a*b ∧ a*b ≤ 1 := by
  have l := mul_le_el t.1 s.1
  have r := mul_le_el t.2 s.1
  rw [zero_times] at l
  rw [one_times] at r
  exact ⟨l, le_trans r s.2⟩

theorem branch_bound (p : Point (Band F)) (h : p.val ∈ cell F n) :
    0 ≤ branch F n p ∧ branch F n p ≤ meshWidth F n := by
  have t := coord_bounds h
  have s : 1 - cellCoord n p.val ≤ 1 := by
    rw [sub_le_iff]
    have k := (translate _ _ (1 : El F)).mpr t.1
    rwa [zero_plus, plus_comm (cellCoord n p.val)] at k
  have v := product_unit t ⟨(sub_nonneg_iff _ _).mpr t.2, s⟩
  have w := product_unit v v
  have l := mul_left w.1 (mesh_pos F n).le
  have r := mul_left w.2 (mesh_pos F n).le
  rw [times_zero] at l
  rw [times_one] at r
  exact ⟨l, r⟩

theorem branch_compatible {p : Point (Band F)} (h : p.val ∈ cell F n)
    (k : p.val ∈ cell F m) : branch F n p = branch F m p := by
  have aux {i j : Nat} (v : i < j) (u : p.val ∈ cell F i) (w : p.val ∈ cell F j) :
      branch F i p = branch F j p := by
    have le := mesh_anti F v
    exact (branch_zero (Or.inl (le_antisymm (le_trans w.2 le) u.1))).trans
      (branch_zero (Or.inr (le_antisymm w.2 (le_trans le u.1)))).symm
  rcases Nat.lt_trichotomy n m with l | e | l
  · exact aux l h k
  · rw [e]
  · exact (aux l k h).symm

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em C

theorem cell_cover (p : Point (Band F)) (hp : 0 < p.val) :
    ∃ n : Nat, radius F (n+1) < p.val ∧ p.val ≤ radius F n := by
  obtain ⟨N, t⟩ := cofinal_radii em C ⟨_, hp⟩
  obtain ⟨k, ⟨l, m⟩, _⟩ := least_unique em (P := fun n => radius F n < p.val)
    ⟨N, (t N le_rfl).2⟩
  cases k with
  | zero =>
    rw [mesh_start] at l
    exact False.elim (not_lt_of_ge p.property.2 l)
  | succ n =>
    exact ⟨n, l, le_of_no_lt em (fun k => Nat.not_succ_le_self n (m n k))⟩

theorem ridge_rule (p : Point (Band F)) :
    ∃! z, z ∈ F.S ∧ ∃ x : El F, x.val = z ∧
      (p.val ≤ 0 → x = 0) ∧ ∀ n, p.val ∈ cell F n → x = branch F n p := by
  rcases split_lt em 0 p.val with t | t
  · obtain ⟨n, l, k⟩ := cell_cover em C p t
    have hn : p.val ∈ cell F n := ⟨l.le, k⟩
    refine ⟨_, ⟨(branch F n p).mem, _, rfl, fun u => (not_le_of_gt t u).elim,
      fun _ h => branch_compatible hn h⟩, ?_⟩
    rintro _ ⟨_, x, rfl, _, h⟩
    exact congrArg El.val (h n hn)
  · refine ⟨_, ⟨(0 : El F).mem, _, rfl, fun _ => rfl, fun n h =>
      (not_lt_of_ge t (lt_of_lt_of_le (radius_pos F (n+1)) h.1)).elim⟩, ?_⟩
    rintro _ ⟨_, x, rfl, h, _⟩
    exact congrArg El.val (h t)

def ridge : RFun (Band F) := fun p => out F _ (ridge_rule em C p)

theorem ridge_spec (p : Point (Band F)) :
    (p.val ≤ 0 → ridge em C p = 0) ∧
    ∀ n, p.val ∈ cell F n → ridge em C p = branch F n p := by
  obtain ⟨x, e, k⟩ := (output_spec (ridge_rule em C p)).2
  exact (show x = ridge em C p from El.ext e) ▸ k

end

end TratadoAnalisis.Chapter20
