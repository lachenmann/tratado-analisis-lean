import TratadoAnalisis.Chapter20.Mesh

/-! §20.7.4. Derivabilidad en las ramas, sus uniones y el punto de acumulación. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {n : Nat} {p : Point (Band F)}

theorem patch_deriv {f g h : RFun D} {q : Point D}
    (k : Deriv g q d) (l : Deriv h q d) (u : f q = g q) (v : f q = h q)
    (t : Near D q.val (fun x => f x = g x ∨ f x = h x)) : Deriv f q d := by
  obtain ⟨r, z⟩ := t
  refine ⟨k.1, fun ε => ?_⟩
  have b : Near (puncture q) q.val (fun x => x.val ∈ ball q.val r) := ⟨r, fun _ _ a => a⟩
  apply (((k.2 ε).and (l.2 ε)).and b).mono
  intro x hx
  rcases z ⟨_, x.property.1⟩ x.property.2 hx.2 with e | e
  · have a : slope f q x = slope g q x := by rw [slope, slope, e, u]
    rw [a]
    exact hx.1.1
  · have a : slope f q x = slope h q x := by rw [slope, slope, e, v]
    rw [a]
    exact hx.1.2

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em

theorem branch_derivative (n : Nat) (p : Point (Band F)) :
    ∃ d, Deriv (branch F n) p d ∧
      ((p.val = radius F (n+1) ∨ p.val = radius F n) → d = 0) := by
  have a := band_acc p
  let inv := recip _ (ne_of_gt (mesh_pos F n))
  have u : Deriv (D := Band F) (fun x => cellCoord n x.val) p ((1-0)*inv + (p.val-radius F (n+1))*0) :=
    ((deriv_inclusion p a).sub em (deriv_const p a (radius F (n+1)))).mul em (deriv_const p a inv)
  have v := u.mul em ((deriv_const p a 1).sub em u)
  refine ⟨_, (v.square em).scale em (meshWidth F n), fun k => ?_⟩
  have z : hump (cellCoord n p.val) = 0 :=
    hump_zero (k.imp (fun e => by rw [e, coord_left]) (fun e => by rw [e, coord_right]))
  change meshWidth F n * (hump (cellCoord n p.val) * _ + hump (cellCoord n p.val) * _) = 0
  rw [z, zero_times, plus_zero, times_zero]

theorem branch_flat (k : p.val = radius F (n+1) ∨ p.val = radius F n) :
    Deriv (branch F n) p 0 := by
  obtain ⟨d, t, e⟩ := branch_derivative em n p
  exact e k ▸ t

include C

theorem ridge_node (h : p.val = radius F n) : Deriv (ridge em C) p 0 := by
  have l : radius F (n+1) < p.val := h.symm ▸ mesh_step F n
  have k := (ridge_spec em C p).2 n ⟨l.le, le_of_eq h⟩
  have u := branch_flat em (p := p) (n := n) (Or.inr h)
  cases n with
  | zero =>
    obtain ⟨r, t⟩ := open_above _ _ l
    refine u.congr ⟨r, fun x _ b => ?_⟩ k.symm
    have v : radius F 1 < x.val := t b
    exact ((ridge_spec em C x).2 0 ⟨v.le, by rw [mesh_start]; exact x.property.2⟩).symm
  | succ i =>
    have r : p.val < radius F i := h.symm ▸ mesh_step F i
    have v := branch_flat em (p := p) (n := i) (Or.inl h)
    have e := (ridge_spec em C p).2 i ⟨le_of_eq h.symm, r.le⟩
    apply patch_deriv u v k e
    obtain ⟨s, t⟩ := open_segment _ _ p.val ⟨l, r⟩
    refine ⟨s, fun x _ b => ?_⟩
    rcases comparable x.val (radius F (i+1)) with j | j
    · exact Or.inl ((ridge_spec em C x).2 (i+1) ⟨(t b).1.le, j⟩)
    · exact Or.inr ((ridge_spec em C x).2 i ⟨j, (t b).2.le⟩)

theorem ridge_origin (h : p.val = 0) : Deriv (ridge em C) p 0 := by
  refine deriv_iff.mpr ⟨band_acc p, fun ε => ?_⟩
  obtain ⟨N, k⟩ := cofinal_radii em C ε
  refine ⟨eta F N, fun z b => ?_⟩
  let y : Point (Band F) := ⟨_, z.property.1⟩
  have e := (ridge_spec em C p).1 (le_of_eq h)
  change mag (slope (ridge em C) p z - 0) < ε.val
  rw [minus_zero]
  rcases split_lt em 0 z.val with l | l
  · obtain ⟨n, left, right⟩ := cell_cover em C y l
    have t : z.val < radius F N := by
      change mag (z.val-p.val) < radius F N at b
      rwa [h, minus_zero, mag_of_nonneg l.le] at b
    have j : N ≤ n := Nat.le_of_not_gt fun a =>
      not_lt_of_ge (le_trans (mesh_anti F a) left.le) t
    have w : y.val ∈ cell F n := ⟨left.le, right⟩
    have bound := branch_bound y w
    have s := slope_spec (ridge em C) p z
    change (z.val - p.val) * slope (ridge em C) p z = ridge em C y - ridge em C p at s
    rw [h, minus_zero, e, minus_zero, (ridge_spec em C y).2 n w] at s
    apply (scale_lt _ _ l).mp
    have eq := congrArg mag s
    rw [mag_mul, mag_of_nonneg l.le, mag_of_nonneg bound.1] at eq
    rw [times_comm, eq]
    have a := bound.2
    rw [mesh_factor] at a
    exact lt_of_le_of_lt (le_trans a (mul_left left.le (radius_pos F n).le))
      ((scale_lt _ _ l).mpr (k n j).2)
  · have v := (ridge_spec em C y).1 l
    have a : slope (ridge em C) p z = 0 := by
      apply (slope_eq _ _ _).mpr
      change _ * 0 = ridge em C y - ridge em C p
      rw [times_zero, v, e, sub_same]
    rw [a, mag_zero]
    exact ε.property

theorem ridge_differentiable (p : Point (Band F)) : DifferentiableAt (ridge em C) p := by
  rcases split_lt em 0 p.val with t | t
  · obtain ⟨n, l, r⟩ := cell_cover em C p t
    rcases em (p.val = radius F n) with e | e
    · exact ⟨0, ridge_node em C e⟩
    obtain ⟨d, h, _⟩ := branch_derivative em n p
    obtain ⟨s, k⟩ := open_segment _ _ p.val ⟨l, lt_of_le_of_ne r e⟩
    exact ⟨d, h.congr ⟨s, fun x _ b => ((ridge_spec em C x).2 n (segment_sub (k b))).symm⟩
      ((ridge_spec em C p).2 n ⟨l.le, r⟩).symm⟩
  · rcases em (p.val = 0) with e | e
    · exact ⟨0, ridge_origin em C e⟩
    obtain ⟨s, k⟩ := open_below _ _ (lt_of_le_of_ne t e)
    exact ⟨0, (deriv_const p (band_acc p) 0).congr ⟨s, fun x _ b =>
      ((ridge_spec em C x).1 (show x.val < 0 from k b).le).symm⟩
      ((ridge_spec em C p).1 t).symm⟩

end

end TratadoAnalisis.Chapter20
