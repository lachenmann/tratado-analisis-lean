import TratadoAnalisis.Chapter18.HeineBorel

/-! §§18.5.1–2. Una cubierta de la imagen vuelve al compacto con sus mismos
índices. El complemento abierto permite levantar todas las preimágenes
relativas mediante una sola fórmula. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17
open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.FunctionImage

noncomputable section

variable {F : OrderedFieldData.{u}} {D K A : Set (El F)}

/-- Imagen de una parte del dominio bajo el triple original de la función. -/
theorem imageSet_graph (f : RFun D) (sub : K ⊆ D) :
    encode (imageSet (restrictFun f sub)) =
      functionImage (encode D) F.S (funTriple f) (encode K) := by
  apply ZFSet.ext
  intro y
  constructor
  · intro h
    obtain ⟨z, ⟨p, rfl⟩, rfl⟩ := (ZFSet.mem_sep.mp h).2
    exact mem_functionImage_iff.mpr ⟨(restrictFun f sub p).mem, p.val.val,
      mem_encode.mpr p.property, funTriple_value f ⟨_, sub p.property⟩⟩
  · intro h
    obtain ⟨_, v, hv, e⟩ := mem_functionImage_iff.mp h
    obtain ⟨x, hx, rfl⟩ := (ZFSet.mem_sep.mp hv).2
    let p : Point D := ⟨x, sub hx⟩
    rw [functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function f))
      (argument_mem p) e (funTriple_value f p)]
    exact mem_encode.mpr ⟨⟨x, hx⟩, rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em in
theorem open_lift (hc : ClosedSet K) (h : RelativeOpen K A) :
    OpenSet (Kᶜ ∪ A) ∧ K ∩ (Kᶜ ∪ A) = A := by
  constructor
  · intro x hx
    rcases hx with t | t
    · obtain ⟨r, b⟩ := hc x t
      exact ⟨r, fun _ k => Or.inl (b k)⟩
    · obtain ⟨r, b⟩ := (relative_balls h.sub).mp h x t
      refine ⟨r, fun y hy => ?_⟩
      exact (em (y ∈ K)).elim (fun k => Or.inr (b ⟨k, hy⟩)) Or.inl
  · apply Set.ext
    intro x
    exact ⟨fun t => t.2.elim (fun k => False.elim (k t.1)) id,
      fun t => ⟨h.sub t, Or.inr t⟩⟩

include em in
theorem compact_image {f : RFun K} (hK : Compact K) (hf : Cont f) :
    Compact (imageSet f) := by
  intro I U ho hu
  let W := fun i => Kᶜ ∪ effective f (U i)
  have hw : ∀ i, OpenSet (W i) ∧ K ∩ W i = effective f (U i) :=
    fun i => open_lift em hK.closed (cont_open_iff.mp hf _ (ho i))
  have cover : Covers K W := by
    intro x hx
    obtain ⟨i, hi⟩ := hu (f ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
    exact ⟨i, Or.inr ⟨hx, hi⟩⟩
  obtain ⟨l, hl⟩ := hK W (fun i => (hw i).1) cover
  refine ⟨l, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨i, hi, h⟩ := hl _ p.property
  have k : p.val ∈ K ∩ W i := ⟨p.property, h⟩
  rw [(hw i).2] at k
  obtain ⟨_, t⟩ := k
  exact ⟨i, hi, t⟩

include em in
theorem compact_image_restrict {f : RFun D} (hK : Compact K) (hf : Cont f) (sub : K ⊆ D) :
    Compact (imageSet (restrictFun f sub)) :=
  compact_image em hK (hf.restrict sub)

include em C in
theorem image_closed_bounded {f : RFun K} (hK : Compact K) (hf : Cont f) :
    ClosedSet (imageSet f) ∧ BoundedDomain (imageSet f) :=
  (heine_borel em C).mp (compact_image em hK hf)

include em C in
theorem bounded_on_compact {f : RFun K} (hK : Compact K) (hf : Cont f) : BoundedFun f := by
  obtain ⟨M, p, t⟩ := bounded_inclusion_iff.mp (image_closed_bounded em C hK hf).2
  exact ⟨M, p, fun x => t ⟨f x, x, rfl⟩⟩

end

end TratadoAnalisis.Chapter18
