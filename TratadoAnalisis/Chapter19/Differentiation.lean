import TratadoAnalisis.Chapter19.Examples
import TratadoAnalisis.Chapter19.Approximation
import TratadoAnalisis.Chapter19.Gap

/-! Capítulo 19. Derivación relativa con control de los dominios. -/

namespace TratadoAnalisis.Chapter19

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

theorem derivative_characterization (em : ∀ P : Prop, P ∨ ¬P)
    {f : RFun D} {p : Point D} (h : DifferentiableAt f p) :
    FirstOrder f p (derivative em h) ∧ ContAt f p ∧
      ∀ L, FirstOrder f p L → L = derivative em h :=
  ⟨first_order_iff.mpr (derivative_spec em h),(derivative_spec em h).cont em,
    fun _ k => (first_order_iff.mp k).unique em (derivative_spec em h)⟩

end

end TratadoAnalisis.Chapter19
