import TratadoAnalisis.Chapter17.Core

/-! §17.1.2. Continuidad mediante imágenes de bolas relativas y triples. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.FunctionImage

variable {f : RFun D} {p : Point D}

/-- A diferencia de la bola de §16.1.3, la parte de entrada contiene al centro. -/
def localImage (f : RFun D) (p : Point D) (r : Rad F) :=
  functionImage (encode D) F.S (funTriple f) (encode (D ∩ ball p.val r))

theorem local_image_iff {r ε : Rad F} :
    localImage f p r ⊆ encode (ball (f p) ε) ↔
      ∀ x : Point D, x.val ∈ ball p.val r → f x ∈ ball (f p) ε := by
  constructor
  · intro h x b
    exact mem_encode.mp (h (mem_functionImage_iff.mpr
      ⟨(f x).mem, x.val.val, mem_encode.mpr ⟨x.property, b⟩, funTriple_value f x⟩))
  · intro h y hy
    obtain ⟨_, u, hu, e⟩ := mem_functionImage_iff.mp hy
    obtain ⟨x, ⟨hx, b⟩, rfl⟩ := (ZFSet.mem_sep.mp hu).2
    let t : Point D := ⟨x, hx⟩
    rw [functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function f))
      (argument_mem t) e (funTriple_value f t)]
    exact mem_encode.mpr (h t b)

theorem image_contains_center (f : RFun D) (p : Point D) (r : Rad F) :
    (f p).val ∈ localImage f p r :=
  mem_functionImage_iff.mpr ⟨(f p).mem, p.val.val,
    mem_encode.mpr ⟨p.property, center _ _⟩, funTriple_value f p⟩

theorem continuous_image_iff :
    ContAt f p ↔ ∀ ε : Rad F, ∃ δ : Rad F, localImage f p δ ⊆ encode (ball (f p) ε) := by
  constructor
  · intro h ε
    obtain ⟨δ, t⟩ := h ε
    exact ⟨δ, local_image_iff.mpr t⟩
  · intro h ε
    obtain ⟨δ, t⟩ := h ε
    exact ⟨δ, local_image_iff.mp t⟩

theorem triple_continuous_iff {g : ZFSet.{u}} (hg : IsFunctionTriple (encode D) F.S g) :
    ContAt (readFun hg) p ↔ ∀ ε : Rad F, ∃ δ : Rad F,
      functionImage (encode D) F.S g (encode (D ∩ ball p.val δ)) ⊆
        encode (ball (readFun hg p) ε) := by
  rw [continuous_image_iff]
  unfold localImage
  rw [triple_read]

end

end TratadoAnalisis.Chapter17
