import TratadoAnalisis.Chapter19.Inverse
import TratadoAnalisis.Chapter19.Lateral

/-! §19.7.5. Dos ramas separadas cuyo contacto en la imagen rompe la continuidad inversa. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

def separatedRays (F : OrderedFieldData.{u}) : Set (El F) :=
  {x | 0 ≤ x ∨ x < -1}

def Touch (x y : El F) := (0 ≤ x ∧ y = x) ∨ (x < -1 ∧ y = x+1)

theorem touch_rule (z : Point (separatedRays F)) :
    ∃! v, v ∈ F.S ∧ ∃ y : El F, Touch z.val y ∧ y.val = v := by
  have t : ∃ y, Touch z.val y := by
    rcases z.property with h|h
    · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨h,rfl⟩⟩
  obtain ⟨y,hy⟩ := t
  refine ⟨y.val,⟨y.mem,y,hy,rfl⟩,?_⟩
  rintro _ ⟨_,x,hx,rfl⟩
  apply congrArg El.val
  have dis : 0 ≤ z.val → z.val < -1 → False :=
    fun h k => (not_lt_of_ge h) (lt_trans k (neg_one_lt_zero F))
  rcases hx with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases hy with ⟨k,rfl⟩|⟨k,rfl⟩
  · rfl
  · exact (dis h k).elim
  · exact (dis k h).elim
  · rfl

def touching (F : OrderedFieldData.{u}) : RFun (separatedRays F) :=
  fun z => out F _ (touch_rule z)

theorem touching_spec (z : Point (separatedRays F)) : Touch z.val (touching F z) := by
  obtain ⟨y,h,e⟩ := (output_spec (touch_rule z)).2
  exact (show y = touching F z from El.ext e) ▸ h

theorem touching_injective (F : OrderedFieldData.{u}) : Function.Injective (touching F) := by
  have neg : ∀ x : El F, x < -1 → x+1 < 0 := by
    intro x h
    have t := (translate_lt _ _ 1).mpr h
    rwa [plus_comm (-1 : El F),plus_neg] at t
  intro p q e
  apply Subtype.ext
  rcases touching_spec p with ⟨h,k⟩|⟨h,k⟩ <;> rcases touching_spec q with ⟨l,t⟩|⟨l,t⟩ <;>
    rw [k,t] at e
  · exact e
  · exact ((not_lt_of_ge h) (lt_of_eq_of_lt e (neg _ l))).elim
  · exact ((not_lt_of_ge l) (lt_of_eq_of_lt e.symm (neg _ h))).elim
  · exact plus_cancel e

def rayOrigin (F : OrderedFieldData.{u}) : Point (separatedRays F) :=
  ⟨0,Or.inl le_rfl⟩

theorem touching_near (z : Point (separatedRays F)) (hz : z.val ∈ ball 0 (unitRad F)) :
    touching F z = z.val := by
  rcases touching_spec z with h|h
  · exact h.2
  have k := ((error_lt z.val 0 1).mp hz).1
  change 0 + -1 < z.val at k
  rw [zero_plus] at k
  exact ((not_lt_of_ge k.le) h.1).elim

theorem inverse_discontinuous (F : OrderedFieldData.{u}) :
    Deriv (touching F) (rayOrigin F) 1 ∧ (1 : El F) ≠ 0 ∧
    ¬ ContAt (inverseReal (touching_injective F)) (img (touching F) (rayOrigin F)) := by
  let p := rayOrigin F
  have hp : touching F p = 0 := touching_near p (center 0 _)
  have k := side_acc_right (p := p) (pos_one F) (fun _ t => Or.inl t.1.le)
  have ha : p.val ∈ derived (separatedRays F) := derived_mono (fun _ t => t.1.1) k
  refine ⟨(deriv_inclusion p ha).congr ⟨unitRad F,fun z _ h =>
    (touching_near z h).symm⟩ hp.symm,ne_of_gt (pos_one F),?_⟩
  intro hc
  obtain ⟨δ,d⟩ := hc (unitRad F)
  obtain ⟨t,ht,bt⟩ := (endpoints (neg_one_lt_zero F)).2 δ
  have hn : t-1 < -1 := by
    have w := (translate_lt _ _ (-1)).mpr ht.2
    rwa [zero_plus] at w
  let z : Point (separatedRays F) := ⟨t-1,Or.inr hn⟩
  have eq : touching F z = t := by
    rcases touching_spec z with h|h
    · exact ((not_lt_of_ge h.1) (lt_trans hn (neg_one_lt_zero F))).elim
    · exact h.2.trans (minus_plus _ _)
  have e : touching F z ∈ ball (touching F p) δ := by rwa [eq,hp]
  have v := d (img (touching F) z) e
  rw [inverse_left,inverse_left] at v
  have b := ((error_lt z.val 0 1).mp v).1
  change 0 + -1 < z.val at b
  rw [zero_plus] at b
  exact (not_lt_of_ge b.le) hn

end

end TratadoAnalisis.Chapter19
