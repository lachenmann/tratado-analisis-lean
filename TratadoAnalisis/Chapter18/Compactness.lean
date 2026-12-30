import TratadoAnalisis.Chapter18.Indexed
import TratadoAnalisis.Chapter18.Sequential
import TratadoAnalisis.Chapter18.HeineCantor
import TratadoAnalisis.Chapter18.Intermediate

/-! §18.9.4. Interfaz del capítulo 18. Los extremos se alcanzan en puntos del
dominio. La conexidad de la imagen rellena todo el intervalo entre ellos. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {K A B D : Set (El F)}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem compact_interval_range {f : RFun K} (hk : Compact K) (hne : K.Nonempty)
    (hi : Interval K) (hf : Cont f) :
    ∃ p q : Point K, f p ≤ f q ∧ imageSet f = closedSegment (f p) (f q) := by
  obtain ⟨p, q, h⟩ := weierstrass em C hk hne hf
  have hpq := (h q).1
  refine ⟨p, q, hpq, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact h x
  · exact interval_image em C hf hi (f p) ⟨p, rfl⟩ (f q) ⟨q, rfl⟩ hpq

theorem closed_segment_range {a b : El F} {f : RFun (closedSegment a b)}
    (hab : a ≤ b) (hf : Cont f) :
    ∃ p q : Point (closedSegment a b),
      f p ≤ f q ∧ imageSet f = closedSegment (f p) (f q) :=
  compact_interval_range em C (compact_interval em C hab) ⟨a, le_rfl, hab⟩
    (interval_closedSegment a b) hf

theorem closed_segment_graph {a b : El F} {f : RFun D} (hab : a ≤ b)
    (sub : closedSegment a b ⊆ D) (hf : Cont f) :
    ∃ p q : Point (closedSegment a b),
      Foundations.FunctionImage.functionImage (encode D) F.S (funTriple f)
        (encode (closedSegment a b)) =
      encode (closedSegment (restrictFun f sub p) (restrictFun f sub q)) := by
  obtain ⟨p, q, _, h⟩ := closed_segment_range em C hab (hf.restrict sub)
  exact ⟨p, q, (imageSet_graph f sub).symm.trans (congrArg encode h)⟩

end

end TratadoAnalisis.Chapter18
