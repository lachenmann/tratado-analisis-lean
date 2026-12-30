import TratadoAnalisis.Chapter24.Boundary
import TratadoAnalisis.Chapter23.Graphs
import TratadoAnalisis.Chapter24.Flat
import TratadoAnalisis.Chapter24.Primitive
import TratadoAnalisis.Chapter24.UniformExample

/-! Capítulo 24. Series de potencias y analiticidad en un cuerpo ordenado completo. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple

theorem series_graph (em : ∀ p : Prop, p ∨ ¬p) (A : RealSeq F) (c : El F) :
    IsFunctionTriple (encode (convergence A c)) F.S (funTriple (powerSum em A c)) ∧
    ∀ p : Point (convergence A c),
      ∃! g, IsFunctionTriple omegaTA F.S g ∧ ∀ n,
        FunctionValue omegaTA F.S g (natEncode n) (term A c p.val n).val :=
  ⟨funTriple_function _,evaluation_unique (terms A c _)⟩

end

end TratadoAnalisis.Chapter24
