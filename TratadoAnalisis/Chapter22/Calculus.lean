import TratadoAnalisis.Chapter22.Examples
import TratadoAnalisis.Chapter22.Step

/-! §22.6. Reconstrucción, linealidad, cambio de origen y determinación hasta los extremos. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {f g : RFun D} {u v : RFun (closedSegment a b)}

theorem accum_reconstruction (h : Integrable f a b) (hu : Primitive f u)
    (hab : a ≤ b) (p : Point (closedSegment a b)) :
    accum em C h p = u p - u (lo hab) :=
  hu.increment em C (p := lo hab) (q := p) (accum_spec em C h p)

theorem accum_linear (h : Integrable f a b) (k : Integrable g a b) (r s : El F) :
    ∃ t : Integrable (addFun (scaleFun r f) (scaleFun s g)) a b,
      ∀ p, accum em C t p = r * accum em C h p + s * accum em C k p := by
  have t := (integral_spec em h).linear (integral_spec em k) r s
  exact ⟨⟨_,t⟩,fun p => (accum_spec em C _ p).unique em
    ((accum_spec em C h p).linear (accum_spec em C k p) r s)⟩

theorem accum_base (h : Integrable f a b) (p : Point (closedSegment a b)) :
    let t := h.subsegment em C p.property.1 p.property.2 le_rfl
    ∀ q : Point (closedSegment p.val b),
      accum em C t q = accum em C h ⟨_,le_trans p.property.1 q.property.1,q.property.2⟩ -
        accum em C h p :=
  fun q => (accum_spec em C _ q).unique em (accum_increment em C h
    (p := p) (q := ⟨_,le_trans p.property.1 q.property.1,q.property.2⟩) q.property.1)

theorem accum_injective (hab : a < b) (h : Integrable u a b) (k : Integrable v a b)
    (hu : Cont u) (hv : Cont v) (e : accum em C h = accum em C k) : u = v := by
  funext p
  have s := accum_deriv em C h (interval_acc em hab p) (hu p)
  rw [e] at s
  exact s.unique em (accum_deriv em C k (interval_acc em hab p) (hv p))

end

end TratadoAnalisis.Chapter22
