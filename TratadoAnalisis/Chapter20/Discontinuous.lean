import TratadoAnalisis.Chapter20.Ridge

/-! §20.7.4. El valor medio entre un nodo y el punto medio de la celda da un testigo de discontinuidad. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def threshold (F : OrderedFieldData.{u}) := hump (half (1 : El F)) * hump (half (1 : El F))

theorem threshold_pos (F : OrderedFieldData.{u}) : 0 < threshold F := by
  have p := pos_one F
  have t := mul_pos_el (half_pos p) ((sub_pos_iff _ _).mpr (half_lt p))
  exact mul_pos_el t t

def origin (F : OrderedFieldData.{u}) : Point (Band F) :=
  ⟨0, (neg_one_lt_zero F).le, (pos_one F).le⟩

theorem cell_points (F : OrderedFieldData.{u}) (n : Nat) :
    ∃ p q : Point (Band F), p.val = radius F (n+1) ∧ q.val ∈ cell F n ∧
      p.val < q.val ∧ cellCoord n q.val = half 1 := by
  let L := radius F (n+1)
  let w := meshWidth F n
  have l : L < L + half w := lt_plus _ (half_pos (mesh_pos F n))
  have k : L + half w < radius F n := by
    have t := (translate_lt _ _ L).mpr (half_lt (mesh_pos F n))
    unfold meshWidth at t
    rw [minus_plus, plus_comm] at t
    exact t
  have p : L ∈ cell F n := ⟨le_rfl, (mesh_step F n).le⟩
  have q : L + half w ∈ cell F n := ⟨l.le, k.le⟩
  refine ⟨⟨L, cell_sub F n p⟩, ⟨_, cell_sub F n q⟩, rfl, q, l, ?_⟩
  apply times_cancel (ne_of_gt (mesh_pos F n))
  rw [coord_spec]
  change L + half w - L = half (1 : El F) * w
  rw [cancel_increment (show L + half w = L + half w from rfl)]
  change w * halfUnit F = 1 * halfUnit F * w
  rw [one_times, times_comm]

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em C

def ridgeDeriv : RFun (Band F) := fun p => derivative em (ridge_differentiable em C p)

theorem ridge_deriv_spec (p : Point (Band F)) : Deriv (ridge em C) p (ridgeDeriv em C p) :=
  derivative_spec em (ridge_differentiable em C p)

theorem steep_point (n : Nat) :
    ∃ x : Point (Band F), 0 < x.val ∧ x.val < radius F n ∧ threshold F ≤ ridgeDeriv em C x := by
  obtain ⟨p, q, hp, hq, l, e⟩ := cell_points F n
  have b : p.val ∈ cell F n := by rw [hp]; exact ⟨le_rfl, (mesh_step F n).le⟩
  have hc : Cont (ridge em C) := fun x => (ridge_deriv_spec em C x).cont em
  obtain ⟨x, hx, t, ht, eq⟩ := mean_increment em C hc
    (fun z _ => ridge_differentiable em C z) l
  have u := (ridge_spec em C p).2 n b
  rw [branch_zero (Or.inl hp)] at u
  have v := (ridge_spec em C q).2 n hq
  rw [branch, e] at v
  rw [u, v, minus_zero, ht.unique em (ridge_deriv_spec em C x)] at eq
  have d : q.val - p.val ≤ meshWidth F n := by
    rw [hp]
    exact (translate _ _ (-(radius F (n+1)))).mpr hq.2
  refine ⟨x, lt_trans (lt_of_lt_of_le (radius_pos F (n+1)) b.1) hx.1,
    lt_of_lt_of_le hx.2 hq.2, ?_⟩
  apply (Chapter12.scale _ _ ((sub_pos_iff _ _).mpr l)).mp
  rw [← eq, times_comm (meshWidth F n)]
  exact mul_left d (threshold_pos F).le

theorem discontinuous_derivative :
    (∀ p, Deriv (ridge em C) p (ridgeDeriv em C p)) ∧
    ridgeDeriv em C (origin F) = 0 ∧ ¬ ContAt (ridgeDeriv em C) (origin F) := by
  have z := (ridge_deriv_spec em C (origin F)).unique em (ridge_origin em C rfl)
  refine ⟨ridge_deriv_spec em C, z, fun h => ?_⟩
  obtain ⟨r, t⟩ := h ⟨_, threshold_pos F⟩
  obtain ⟨n, k⟩ := cofinal_radii em C r
  obtain ⟨x, p, l, b⟩ := steep_point em C n
  have a : x.val ∈ ball (origin F).val r := by
    change mag (x.val - 0) < r.val
    rw [minus_zero, mag_of_nonneg p.le]
    exact lt_trans l (k n le_rfl).2
  have j : mag (ridgeDeriv em C x - ridgeDeriv em C (origin F)) < threshold F := t x a
  rw [z, minus_zero] at j
  exact not_lt_of_ge (le_trans b (sides _).2) j

end

end TratadoAnalisis.Chapter20
