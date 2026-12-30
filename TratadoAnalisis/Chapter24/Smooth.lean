import TratadoAnalisis.Chapter20.TaylorPieces
import TratadoAnalisis.Chapter23.Core

/-! §24.8. Familias de derivadas de todos los órdenes en el mismo dominio. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

def SmoothChain (f : FunSeq D) := ∀ k p, Deriv (f k) p (f (k+1) p)

theorem SmoothChain.restrict {f : FunSeq D} (h : SmoothChain f)
    (sub : E ⊆ D) (he : OpenSet E) : SmoothChain (restrictSeq f sub) := by
  intro n p
  exact (h n ⟨_, sub p.property⟩).restrict sub p.property
    (open_acc he p.property)

end

end TratadoAnalisis.Chapter24
