import TratadoAnalisis.Chapter21.PartitionCodes

/-! Capítulo 21. Integral de Riemann–Darboux con extremos tipados. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

open Foundations.FunctionSpace Foundations.FunctionTriple

def upperDomain (f : RFun D) (a : El F) := {b | Integrable f a b}

def integralMap (em : ∀ p : Prop, p ∨ ¬p) (f : RFun D) (a : El F) :
    RFun (upperDomain f a) :=
  fun p => integral em (show Integrable f a p.val from p.property)

theorem integralMap_graph (em : ∀ p : Prop, p ∨ ¬p) (f : RFun D) (a : El F) :
    IsFunctionTriple (encode (upperDomain f a)) F.S (funTriple (integralMap em f a)) ∧
    ∀ p : Point (upperDomain f a), HasIntegral f a p.val (integralMap em f a p) :=
  ⟨funTriple_function _,fun p => integral_spec em p.property⟩

end

end TratadoAnalisis.Chapter21
