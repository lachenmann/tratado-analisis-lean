import TratadoAnalisis.Chapter16.Graphs

/-! §16.1. Fórmulas con radios reales y exclusión de los puntos aislados. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable {f g : RFun D}

theorem punctured_acc :
    a ∈ derived D ↔ ∀ r : El F, 0 < r → ∃ x ∈ D, 0 < mag (x-a) ∧ mag (x-a) < r :=
  ⟨fun h r p => acc_distance.mp h ⟨r, p⟩,
    fun h => acc_distance.mpr fun r => h r.val r.property⟩

theorem near_iff {P : Point D → Prop} :
    Near D a P ↔ ∃ δ : El F, 0 < δ ∧ ∀ x : Point D,
      0 < mag (x.val-a) → mag (x.val-a) < δ → P x := by
  constructor
  · rintro ⟨r, t⟩
    refine ⟨r.val, r.property, fun x hx b => t x ?_ b⟩
    intro e
    rw [e, sub_same, mag_zero] at hx
    exact lt_irrefl _ hx
  · rintro ⟨δ, p, h⟩
    exact ⟨⟨δ, p⟩, fun x k t => h x (dist_pos k) t⟩

theorem limit_iff (ha : a ∈ derived D) :
    HasLimit f a L ↔ ∀ ε : El F, 0 < ε → ∃ δ : El F, 0 < δ ∧ ∀ x : Point D,
      0 < mag (x.val-a) → mag (x.val-a) < δ → mag (f x-L) < ε :=
  ⟨fun h ε p => near_iff.mp (h.2 ⟨ε, p⟩),
    fun h => ⟨ha, fun ε => near_iff.mpr (h ε.val ε.property)⟩⟩

theorem no_limit_isolated (h : Isolated D a) : ¬ HasLimit f a L := by
  rintro ⟨ha, _⟩
  obtain ⟨r, t⟩ := h.2
  obtain ⟨x, k, l, b⟩ := acc_iff.mp ha r
  have v : x ∈ ball a r ∩ D := ⟨b, k⟩
  rw [t] at v
  exact l v

theorem punctured_local (h : ∃ r : El F, 0 < r ∧ ∀ x : Point D,
    0 < mag (x.val-a) → mag (x.val-a) < r → f x = g x) :
    HasLimit f a L ↔ HasLimit g a L :=
  local_iff (near_iff.mpr h)

open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.FunctionImage

/-- Versión sin tipos auxiliares del criterio de §16.1.3, para un triple dado. -/
theorem triple_limit_iff {g : ZFSet.{u}} (hg : IsFunctionTriple (encode D) F.S g)
    (ha : a ∈ derived D) :
    HasLimit (readFun hg) a L ↔ ∀ ε : Rad F, ∃ δ : Rad F,
      functionImage (encode D) F.S g (encode (punctured D a δ)) ⊆ encode (ball L ε) := by
  rw [limit_image_iff ha]
  unfold imageBall
  rw [triple_read]

end

end TratadoAnalisis.Chapter16
