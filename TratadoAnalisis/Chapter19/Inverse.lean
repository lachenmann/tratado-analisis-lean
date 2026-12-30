import TratadoAnalisis.Chapter19.Rules

/-! §19.7. Inversión sobre la imagen. El testigo de cada fibra es único. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {f : RFun D} {p : Point D}

theorem inverse_rule (hf : Function.Injective f) (y : Point (imageSet f)) :
    ∃! v, v ∈ F.S ∧ ∃ z : Point D, f z = y.val ∧ z.val.val = v := by
  obtain ⟨x, hx⟩ := y.property
  refine ⟨x.val.val, ⟨x.val.mem, x, hx, rfl⟩, ?_⟩
  rintro _ ⟨_, z, hz, rfl⟩
  rw [hf (hz.trans hx.symm)]

def inverseReal (hf : Function.Injective f) : RFun (imageSet f) :=
  fun y => out F _ (inverse_rule hf y)

def img (f : RFun D) (p : Point D) : Point (imageSet f) := ⟨f p,p,rfl⟩

theorem inverse_left (hf : Function.Injective f) (p : Point D) :
    inverseReal hf (img f p) = p.val := by
  obtain ⟨z, hz, e⟩ := (output_spec (inverse_rule hf (img f p))).2
  have t : z = p := hf hz
  subst z
  exact El.ext e.symm

theorem image_induction (f : RFun D) {P : Point (imageSet f) → Prop}
    (h : ∀ z, P (img f z)) (y : Point (imageSet f)) : P y := by
  obtain ⟨z, hz⟩ := y.property
  exact (show img f z = y from Subtype.ext hz) ▸ h z

theorem inverse_mem (hf : Function.Injective f) (z : Point (imageSet f)) : inverseReal hf z ∈ D := by
  apply image_induction f (P := fun w => inverseReal hf w ∈ D) _ z
  intro x
  rw [inverse_left]
  exact x.property

theorem inverse_right (hf : Function.Injective f) (z : Point (imageSet f)) :
    f ⟨_,inverse_mem hf z⟩ = z.val := by
  obtain ⟨x,hx⟩ := z.property
  have e : img f x = z := Subtype.ext hx
  subst z
  exact congrArg f (Subtype.ext (inverse_left hf x))

theorem inverse_unique (hf : Function.Injective f) (u : RFun (imageSet f))
    (hu : ∀ z, u (img f z) = z.val) : u = inverseReal hf :=
  funext (image_induction f (P := fun z => u z = inverseReal hf z)
    fun z => (hu z).trans (inverse_left hf z).symm)

theorem image_acc (hf : Function.Injective f) (hc : ContAt f p) (ha : p.val ∈ derived D) :
    f p ∈ derived (imageSet f) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨δ,t⟩ := hc r
  obtain ⟨x,hx,ne,k⟩ := acc_iff.mp ha δ
  let z : Point D := ⟨x,hx⟩
  exact ⟨f z, ⟨z,rfl⟩, fun e => ne (congrArg Subtype.val (hf e)), t z k⟩

theorem inverse_preimage (hf : Function.Injective f) (A : Set (El F)) :
    effective (inverseReal hf) A =
      imageSet (restrictFun f (Set.inter_subset_left : D ∩ A ⊆ D)) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨⟨_,inverse_mem hf ⟨y,hy⟩,h⟩,inverse_right hf ⟨y,hy⟩⟩
  · rintro ⟨z,rfl⟩
    let x : Point D := ⟨z.val,z.property.1⟩
    exact ⟨(img f x).property, (inverse_left hf x).symm ▸ z.property.2⟩

variable (em : ∀ P : Prop, P ∨ ¬P)
include em

theorem inverse_cont (hf : Function.Injective f) (hk : Compact D) (hc : Cont f) :
    Cont (inverseReal hf) := by
  apply (cont_closed_iff em).mpr
  intro A hA
  have k : ClosedSet (effective (inverseReal hf) A) := by
    rw [inverse_preimage]
    exact (compact_image_restrict em (hk.inter_closed em hA) hc Set.inter_subset_left).closed
  exact (relative_closed_iff em).mpr ⟨_, k,
    Set.ext fun _ => ⟨fun t => ⟨effective_sub _ _ t, t⟩, fun t => t.2⟩⟩

theorem inverse_deriv (hf : Function.Injective f) (h : Deriv f p L) (nz : L ≠ 0)
    (hc : ContAt (inverseReal hf) (img f p)) :
    Deriv (inverseReal hf) (img f p) (recip L nz) := by
  let q := img f p
  let v := extension em f p L
  let u : RFun (imageSet f) := fun z => v ⟨_, inverse_mem hf z⟩
  have k : (⟨_,inverse_mem hf q⟩ : Point D) = p := Subtype.ext (inverse_left hf p)
  have hv : ContAt v ⟨_,inverse_mem hf q⟩ := k.symm ▸ (h.factor em).1
  have hu : ContAt u q := hc.compose_all (inverse_mem hf) hv
  have e : u q = L := (congrArg v k).trans (h.factor em).2.1
  have non : u q ≠ 0 := e.symm ▸ nz
  have t := hu.reciprocal non
  have he : reciprocalFun u ⟨q.val,q.property,non⟩ = recip L nz := by
    apply times_cancel nz
    rw [inv_times]
    exact (congrArg (reciprocalFun u ⟨q.val,q.property,non⟩ * ·) e.symm).trans
      (reciprocal_value u _)
  refine deriv_iff.mpr ⟨image_acc hf (h.cont em) h.acc, fun ε => ?_⟩
  obtain ⟨δ,d⟩ := t ε
  obtain ⟨r,hr⟩ := (hu.nonzero_domain non).2
  obtain ⟨s,hs⟩ := neighbor_inter (ball_neighbor q.val r) (ball_neighbor q.val δ)
  refine ⟨s, fun z hz => ?_⟩
  let w : Point (imageSet f) := ⟨z.val,z.property.1⟩
  have hw : z.val ∈ nonzeroDomain u :=
    (show z.val ∈ nonzeroDomain u ∩ ball q.val r by rw [hr]; exact ⟨w.property,(hs hz).1⟩).1
  let b : Point (nonzeroDomain u) := ⟨z.val,hw⟩
  have eq : slope (inverseReal hf) q z = reciprocalFun u b := by
    apply (slope_eq _ _ _).mpr
    have aux := (h.factor em).2.2 ⟨_,inverse_mem hf w⟩
    rw [inverse_right hf w] at aux
    have eq' : (inverseReal hf w-p.val)*u w = z.val-q.val := aux
    change (z.val-q.val)*reciprocalFun u b = inverseReal hf w-inverseReal hf (img f p)
    rw [inverse_left, ← eq', times_assoc, times_comm (u w)]
    have z1 : reciprocalFun u b * u w = 1 := reciprocal_value u b
    rw [z1, times_one]
  have out := d b (hs hz).2
  rw [he] at out
  exact eq.symm ▸ out

theorem inverse_compact_deriv (hf : Function.Injective f) (hk : Compact D)
    (hc : Cont f) (h : Deriv f p L) (nz : L ≠ 0) :
    Deriv (inverseReal hf) (img f p) (recip L nz) :=
  inverse_deriv em hf h nz (inverse_cont em hf hk hc _)

end

end TratadoAnalisis.Chapter19
