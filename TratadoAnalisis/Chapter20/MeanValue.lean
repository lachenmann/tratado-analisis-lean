import TratadoAnalisis.Chapter20.Cauchy
import TratadoAnalisis.Chapter20.Examples
import TratadoAnalisis.Chapter20.Darboux
import TratadoAnalisis.Chapter20.Remainder
import TratadoAnalisis.Chapter20.Discontinuous

/-! Capítulo 20. Derivada interior, valor medio, Darboux y Taylor finito. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple

def interiorDerivative (em : ∀ p : Prop, p ∨ ¬p) {f : RFun (closedSegment a b)}
    (h : InteriorDiff f) : RFun (Chapter15.segment a b) :=
  fun p => derivative em (h ⟨_, segment_sub p.property⟩ p.property)

theorem interiorDerivative_graph (em : ∀ p : Prop, p ∨ ¬p) {f : RFun (closedSegment a b)}
    (h : InteriorDiff f) :
    IsFunctionTriple (encode (Chapter15.segment a b)) F.S (funTriple (interiorDerivative em h)) ∧
    ∀ p : Point (Chapter15.segment a b),
      Deriv f ⟨_,segment_sub p.property⟩ (interiorDerivative em h p) :=
  ⟨funTriple_function _,fun _ => derivative_spec em _⟩

end

end TratadoAnalisis.Chapter20
