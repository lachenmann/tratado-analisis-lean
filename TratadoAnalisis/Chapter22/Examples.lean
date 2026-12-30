import TratadoAnalisis.Chapter22.Substitution
import TratadoAnalisis.Chapter19.Examples

/-! §22.5.5. Ida y vuelta cuadrática y sustitución decreciente. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

theorem square_maps (em : ∀ p : Prop, p ∨ ¬p) (p : Point (closedSegment (-1 : El F) 1)) :
    p.val*p.val ∈ closedSegment (0 : El F) 1 := by
  have t := (mag_le _ _).mpr p.property
  have u := power_le (mag_pos p.val) t 2
  rw [power_one,power_step,power_step,power_zero,one_times,← mag_mul,
    mag_of_nonneg (square_nn em _)] at u
  exact ⟨square_nn em _,u⟩

theorem reflection_maps (p : Point (closedSegment (0 : El F) 1)) :
    1-p.val ∈ closedSegment (0 : El F) 1 := by
  refine ⟨(sub_nonneg_iff _ _).mpr p.property.2,?_⟩
  have t := diff_mono (le_refl (1 : El F)) p.property.1
  rwa [minus_zero] at t

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem round_trip :
    HasIntegral (D := closedSegment (-1 : El F) 1)
      (fun z => z.val*z.val*(z.val+z.val)) (-1) 1 0 := by
  let I := closedSegment (-1 : El F) 1
  let φ : RFun I := fun p => p.val*p.val
  let P : RFun I := fun p => p.val+p.val
  have h := (uniform_inclusion I).cont
  have v : Primitive P φ :=
    ⟨Set.Subset.rfl,h.mul h,fun _ hp => deriv_square em _ (segment_acc hp)⟩
  have s : Cont P := h.add h
  have k := (lt_trans (neg_one_lt_zero F) (pos_one F)).le
  have t := substitution_cont em C (pos_one F) (uniform_inclusion _).cont v
    (square_maps em) s (p := lo k) (q := hi k) k
  have e : (⟨_,square_maps em (hi k)⟩ : Point _) = ⟨_,square_maps em (lo k)⟩ := by
    apply Subtype.ext
    change (1 : El F)*1 = -1 * -1
    rw [neg_times,times_neg,neg_neg_el]
  dsimp only [φ] at t
  rw [e,sub_same] at t
  exact t

theorem reversed_example :
    HasIntegral (D := closedSegment (0 : El F) 1)
      (fun z => (1-z.val)*(-1)) 0 1 (-half 1) := by
  let I := closedSegment (0 : El F) 1
  let φ : RFun I := fun p => 1-p.val
  have l := (uniform_inclusion I).cont
  have k := (pos_one F).le
  have v : Primitive (constFun I (-1)) φ := by
    refine ⟨Set.Subset.rfl,(uniform_const I 1).cont.sub l,fun p hp => ?_⟩
    have ha := segment_acc hp
    have t := (deriv_const p ha 1).sub em (deriv_inclusion p ha)
    have eq : (0 : El F)-1 = -1 := zero_plus _
    rwa [eq] at t
  have s := pullback_cont v.cont (uniform_const I (-1)).cont l reflection_maps
  obtain ⟨d,hd⟩ := integrable_cont em C k Set.Subset.rfl s
  have ord : φ (hi k) ≤ φ (lo k) := by
    change (1 : El F)-1 ≤ 1-0
    rw [sub_same,minus_zero]
    exact k
  have w := substitution_reverse em C (pos_one F) l v reflection_maps
    (p := lo k) (q := hi k) hd ord
  change HasIntegral (inclusion I) (1-1) (1-0) (-d) at w
  rw [sub_same,minus_zero] at w
  have eq := w.unique em (integral_identity em C k)
  rw [one_times,zero_times,minus_zero] at eq
  rw [← eq,neg_neg_el]
  exact hd

end

end TratadoAnalisis.Chapter22
