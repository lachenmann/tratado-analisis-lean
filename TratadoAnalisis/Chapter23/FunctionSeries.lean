import TratadoAnalisis.Chapter23.DerivativeExamples
import TratadoAnalisis.Chapter23.Darboux
import TratadoAnalisis.Chapter23.Triangles

/-! Capítulo 23. Sucesiones y series de funciones sobre dominios reales. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

/-- El criterio de Cauchy da una única función suma sobre el dominio de partida. -/
theorem unique_uniform_sum (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) {s : FunSeq D}
    (h : UniformBlocks s) : ∃! f, UniformLimit (partialSums s) f := by
  obtain ⟨f, k⟩ := (uniform_series_cauchy em C).mpr h
  exact ⟨f, k, fun _ t => t.unique em k⟩

end

end TratadoAnalisis.Chapter23
