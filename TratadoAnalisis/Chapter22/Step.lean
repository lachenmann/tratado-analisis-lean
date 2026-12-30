import TratadoAnalisis.Chapter22.Fundamental
import TratadoAnalisis.Chapter21.Examples
import TratadoAnalisis.Chapter19.Lateral

/-! §22.2.4. La acumulada del escalón tiene un ángulo en el punto de salto. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable (ac : a < c) (cb : c < b)

include ac cb

theorem accum_step (h : Integrable (stepFun em a b c) a b)
    (z : Point (closedSegment a b)) :
    (z.val ≤ c → accum em C h z = 0) ∧ (c ≤ z.val → accum em C h z = z.val-c) := by
  have u := accum_spec em C h z
  have v := step_integral_left em ac cb.le
  constructor
  · intro k
    rcases split_lt em z.val c with l|l
    · have t := exact_constant (f := stepFun em a b c) (r := 0) z.property.1
        (seg_sub le_rfl z.property.2) fun p hp => step_left em (lt_of_le_of_lt hp.2 l)
      rw [zero_times] at t
      exact u.unique em t
    · have e := le_antisymm k l
      exact u.unique em (e.symm ▸ v)
  · intro k
    have t := exact_constant (f := stepFun em a b c) (r := 1) k
      (seg_sub ac.le z.property.2) fun p hp => step_right em hp.1
    have w := v.join t
    rw [zero_plus,one_times] at w
    exact u.unique em w

theorem step_angle (h : Integrable (stepFun em a b c) a b) :
    let p : Point (closedSegment a b) := ⟨c,ac.le,cb.le⟩
    let g := accum em C h
    LeftDeriv g p 0 ∧ RightDeriv g p 1 ∧ ¬ DifferentiableAt g p := by
  intro p g
  have l := side_acc_left (p := p) ac (fun _ k => ⟨k.1.le,le_trans k.2.le cb.le⟩)
  have r := side_acc_right (p := p) cb (fun _ k => ⟨le_trans ac.le k.1.le,k.2.le⟩)
  have val : g p = 0 := (accum_step em C ac cb h p).1 le_rfl
  have hl : LeftDeriv g p 0 := by
    refine (limit_const _ l 0).congr ⟨unitRad F,fun z _ _ => ?_⟩
    apply Eq.symm
    apply (slope_eq g p ⟨_,z.property.1⟩).mpr
    have e : g ⟨_,z.property.1.1⟩ = 0 :=
      (accum_step em C ac cb h _).1 (show z.val < c from z.property.2).le
    rw [times_zero,e,val,sub_same]
  have hr : RightDeriv g p 1 := by
    refine (limit_const _ r 1).congr ⟨unitRad F,fun z _ _ => ?_⟩
    apply Eq.symm
    apply (slope_eq g p ⟨_,z.property.1⟩).mpr
    have e : g ⟨_,z.property.1.1⟩ = z.val-c :=
      (accum_step em C ac cb h _).2 (show c < z.val from z.property.2).le
    rw [times_one,e,val,minus_zero]
  refine ⟨hl,hr,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨u,v⟩ := (both_sides em l r).mp hd
  exact (ne_of_lt (pos_one F)) ((hl.unique em u).trans (hr.unique em v).symm)

end

end TratadoAnalisis.Chapter22
