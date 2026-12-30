import TratadoAnalisis.Chapter24.Entire

/-! §24.9.7. La función plana y las potencias del recíproco. El denominador de cada cociente se comprueba localmente. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)

def invLine (F : OrderedFieldData.{u}) : LineFun F := fun p => quo em 1 p.val

def auxDen : LineFun F :=
  fun x => auxExp em C ⟨invLine em F x * invLine em F x, trivial⟩

def flat : LineFun F := fun x => piece em (0 < x.val) (quo em 1 (auxDen em C x)) 0

def flatTerm (n : Nat) : LineFun F :=
  fun x => flat em C x * powers (invLine em F x) n

theorem flat_step (n : Nat) (x : LinePoint F) :
    flatTerm em C (n+1) x = flatTerm em C n x * invLine em F x := (times_assoc _ _ _).symm

theorem flat_start : flatTerm em C 0 = flat em C :=
  funext fun _ => times_one _

variable {x : LinePoint F}

include em

theorem invLine_eq (h : 0 < x.val) : invLine em F x = recip x.val (ne_of_gt h) := by
  rw [invLine, quo_value em _ (ne_of_gt h), one_times]

theorem invLine_pos (h : 0 < x.val) : 0 < invLine em F x := by
  rw [invLine_eq em h]
  exact recip_pos h

theorem total_recip_deriv {f : RFun D} {p : Point D} (h : Deriv f p L) (nz : f p ≠ 0) :
    Deriv (D := D) (fun z => quo em 1 (f z)) p
      ((-L * recip (f p) nz) * recip (f p) nz) := by
  obtain ⟨hp, r, he⟩ := (h.cont em).nonzero_domain nz
  let q : Point (nonzeroDomain f) := ⟨_, p.property, nz⟩
  have t := h.reciprocal em nz
  refine deriv_iff.mpr ⟨h.acc, fun ε => ?_⟩
  obtain ⟨s, k⟩ := (deriv_iff.mp t).2 ε
  obtain ⟨u, v⟩ := neighbor_inter (ball_neighbor p.val r) (ball_neighbor p.val s)
  refine ⟨u, fun z b => ?_⟩
  have hx : z.val ∈ nonzeroDomain f ∩ ball p.val r := by
    rw [he]
    exact ⟨z.property.1, (v b).1⟩
  let y : Point (puncture q) := ⟨z.val, hx.1, z.property.2⟩
  have e : slope (D := D) (fun w => quo em 1 (f w)) p z = slope (reciprocalFun f) q y := by
    have l : f ⟨_, z.property.1⟩ ≠ 0 := nonzero_value f ⟨_, hx.1⟩
    change (quo em 1 (f ⟨_, z.property.1⟩) - quo em 1 (f p)) * _ = _
    rw [quo_value em _ l, quo_value em _ nz, one_times, one_times]
    rfl
  rw [e]
  exact k y (v b).2

theorem invLine_deriv (h : 0 < x.val) :
    Deriv (invLine em F) x (-(invLine em F x * invLine em F x)) := by
  have k := total_recip_deriv em (deriv_inclusion x (whole_acc _)) (ne_of_gt h)
  rw [neg_times, one_times, neg_times] at k
  rw [invLine_eq em h]
  exact k

include C

theorem den_pos (h : 0 < x.val) : 0 < auxDen em C x := by
  have t := invLine_pos em h
  exact lt_of_lt_of_le (pos_one F) (auxExp_one em C
    (x := ⟨_, trivial⟩) (mul_pos_el t t).le)

theorem flat_eq (h : 0 < x.val) : flat em C x = recip _ (ne_of_gt (den_pos em C h)) := by
  rw [flat, piece_yes em h, quo_value em _ (ne_of_gt (den_pos em C h)), one_times]

theorem flat_pos (h : 0 < x.val) : 0 < flat em C x := by
  rw [flat_eq em C h]
  exact recip_pos (den_pos em C h)

theorem flat_zero (h : x.val ≤ 0) : flat em C x = 0 := piece_no em (not_lt_of_ge h) _ _

theorem flat_term_zero (h : x.val ≤ 0) (n : Nat) : flatTerm em C n x = 0 := by
  rw [flatTerm, flat_zero em C h, zero_times]

theorem flat_cancel (h : 0 < x.val) : flat em C x * auxDen em C x = 1 := by
  rw [flat_eq em C h, inv_times]

theorem flat_deriv_pos (h : 0 < x.val) :
    Deriv (flat em C) x (flatTerm em C 3 x + flatTerm em C 3 x) := by
  let z := invLine em F x
  let u := z * (-(z*z)) + z * (-(z*z))
  let t := auxDen em C x
  have k : Deriv (auxDen em C) x (t * u) :=
    ((invLine_deriv em h).square em).compose_all em (fun _ => Set.mem_univ _) (auxExp_deriv em C _)
  have a := total_recip_deriv em k (ne_of_gt (den_pos em C h))
  obtain ⟨r, l⟩ := open_above _ _ h
  have e : Deriv (flat em C) x ((-(t*u) * flat em C x) * flat em C x) := by
    rw [flat_eq em C h]
    exact a.congr ⟨r, fun y _ b => (piece_yes em (show 0 < y.val from l b) _ _).symm⟩
      (piece_yes em h _ _).symm
  have eq : -(t*u) * flat em C x = -u := by
    rw [neg_times, times_comm t, times_assoc, times_comm t, flat_cancel em C h, times_one]
  have negsum (w : El F) : -(w+w) = -w + -w := by
    symm
    apply neg_eq
    rw [plus_four, opp_plus, plus_zero]
  rw [eq, show -u = z*(z*z) + z*(z*z) from by
    unfold u
    rw [negsum, times_neg, neg_neg_el], plus_times, times_comm _ (flat em C x)] at e
  have v : flatTerm em C 3 x = flat em C x * (z*(z*z)) := by
    rw [flatTerm, power_step, power_step, power_step, power_zero, one_times,
      times_assoc (invLine em F x)]
  rw [v]
  exact e

end

end TratadoAnalisis.Chapter24
