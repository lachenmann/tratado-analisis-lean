import TratadoAnalisis.Chapter19.Inverse
import TratadoAnalisis.Chapter19.Lateral

/-! §§19.5–7. Fracciones, dominio efectivo y necesidad de la pendiente no nula. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

theorem affine_numerator (m b c d x : El F) :
    m*(c*x+d)-(m*x+b)*c = m*d-b*c := by
  rw [times_plus,plus_times,← times_assoc,times_swap m c x,
    ← minus_sum,sub_same,zero_plus]

theorem fractional_affine (em : ∀ P : Prop, P ∨ ¬P) (m b c d : El F)
    (p : Point D) (ha : p.val ∈ derived D) (h : c*p.val+d ≠ 0) :
    Deriv (quotientFun (D := D) (fun z => m*z.val+b) (fun z => c*z.val+d))
      ⟨p.val,p.property,h⟩ ((m*d-b*c)*recip _ h*recip _ h) := by
  rw [← affine_numerator m b c d p.val]
  exact (deriv_affine em p ha m b).quotient em (deriv_affine em p ha c d) h

theorem square_nn (em : ∀ P : Prop, P ∨ ¬P) (x : El F) : 0 ≤ x*x := by
  rcases split_lt em x 0 with h|h
  · have k := ((sub_nonneg_iff _ _).mpr h.le)
    change 0 ≤ 0 + -x at k
    rw [zero_plus] at k
    have w := product_nn k k
    rwa [neg_times,times_neg,neg_neg_el] at w
  exact product_nn h h

theorem square_plus_one (em : ∀ P : Prop, P ∨ ¬P) (x : El F) : x*x+1 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (square_nn em x) (lt_plus _ (pos_one F)))

theorem rational_square (em : ∀ P : Prop, P ∨ ¬P) (p : Point D)
    (ha : p.val ∈ derived D) :
    Deriv (D := D) (fun z => recip _ (square_plus_one em z.val)) p
      ((-(p.val+p.val)*recip _ (square_plus_one em p.val))*recip _ (square_plus_one em p.val)) := by
  let g : RFun D := fun z => z.val*z.val+1
  have k : Deriv g p (p.val+p.val) := by
    have e := (deriv_square em p ha).add em (deriv_const p ha 1)
    rwa [plus_zero] at e
  have t := k.reciprocal em (square_plus_one em p.val)
  have s : D ⊆ nonzeroDomain g := fun x h => ⟨h,square_plus_one em x⟩
  exact t.restrict s p.property ha

theorem isolated_composition (em : ∀ P : Prop, P ∨ ¬P) (F : OrderedFieldData.{u}) :
    let E : Set (El F) := {x : El F | x ≤ 0}
    let g := squareFun F
    let p : Point (Set.univ : Set (El F)) := ⟨0,trivial⟩
    Deriv g p 0 ∧ Deriv (inclusion E) ⟨0,le_refl (0 : El F)⟩ 1 ∧
      effective g E = {0} ∧ (0 : El F) ∉ derived (effective g E) := by
  intro E g p
  have e : effective g E = {0} := by
    ext x
    constructor
    · rintro ⟨_,h⟩
      have t : x*x = 0 := le_antisymm h (square_nn em x)
      apply recover_prop em
      intro k
      have u : x ≠ 0 := k
      exact k (show x = 0 from times_cancel u (t.trans (zero_times x).symm))
    · intro h
      have t : x = 0 := h
      subst x
      exact ⟨trivial,(zero_times _).le⟩
  refine ⟨?_,deriv_inclusion _ ?_,e,?_⟩
  · have h := deriv_square em p (whole_acc p.val)
    change Deriv g p (0+0) at h
    rwa [zero_plus] at h
  · have k := side_acc_left (p := (⟨0,le_refl (0 : El F)⟩ : Point E)) (neg_one_lt_zero F)
      (fun _ t => t.2.le)
    exact derived_mono (fun _ t => t.1.1) k
  · rw [e,derived_single em]
    exact Set.notMem_empty _

theorem inverse_zero_slope (em : ∀ P : Prop, P ∨ ¬P) {f : RFun D}
    {p : Point D} (hf : Function.Injective f) (h : Deriv f p 0) :
    ¬ DifferentiableAt (inverseReal hf) (img f p) := by
  rintro ⟨d,k⟩
  have t := h.compose_all em (v := inverseReal hf) (fun z => (img f z).property) k
  have eq : (fun z : Point D => inverseReal hf (img f z)) = inclusion D :=
    funext (inverse_left hf)
  change Deriv (fun z => inverseReal hf (img f z)) p (d*0) at t
  rw [eq,times_zero] at t
  exact (ne_of_lt (pos_one F)) (t.unique em (deriv_inclusion p h.acc))

theorem compact_counterexample (em : ∀ P : Prop, P ∨ ¬P) (C : Complete F) :
    let K := closedSegment (0 : El F) 1
    let p : Point K := ⟨0,le_rfl,(pos_one F).le⟩
    let g : RFun K := fun z => z.val*z.val
    Compact K ∧ Cont g ∧ Deriv g p 0 ∧ ∃ hf : Function.Injective g,
      Cont (inverseReal hf) ∧ ¬ DifferentiableAt (inverseReal hf) (img g p) := by
  intro K p g
  have aux : ∀ x : El F, powers x 2 = x*x := fun x => by
    rw [power_step,power_step,power_zero,one_times]
  have hf : Function.Injective g := by
    intro x y e
    have t : powers x.val 2 = powers y.val 2 := (aux _).trans (e.trans (aux _).symm)
    exact Subtype.ext (le_antisymm (power_reflect em y.property.1 t.le)
      (power_reflect em x.property.1 t.ge))
  have hk := compact_interval em C (pos_one F).le
  have hc : Cont g := (continuous_square F).restrict (Set.subset_univ K)
  have h := deriv_square em p (mag_restricted F).acc
  change Deriv g p (0+0) at h
  rw [zero_plus] at h
  exact ⟨hk,hc,h,hf,inverse_cont em hf hk hc,inverse_zero_slope em hf h⟩

end

end TratadoAnalisis.Chapter19
