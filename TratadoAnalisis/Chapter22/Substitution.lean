import TratadoAnalisis.Chapter22.Parts
import TratadoAnalisis.Chapter19.Rules

/-! §22.5. Sustitución con extremos en cualquier orden y sin inyectividad. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {d : El F} {v P : RFun (closedSegment a b)} {f : RFun (closedSegment c d)}
variable {p q : Point (closedSegment a b)}

def pullback (f : RFun (closedSegment c d)) (P : RFun (closedSegment a b))
    (r : ∀ z, v z ∈ closedSegment c d) : RFun (closedSegment a b) :=
  fun z => f ⟨_,r z⟩ * P z

theorem pullback_cont (hv : Cont v) (hp : Cont P) (hf : Cont f)
    (r : ∀ z, v z ∈ closedSegment c d) : Cont (pullback f P r) :=
  (hv.compose_all hf r).mul hp

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable (cd : c < d) (hf : Cont f) (hv : Primitive P v) (r : ∀ z, v z ∈ closedSegment c d)
include cd hf hv

theorem accum_chain (h : Integrable f c d) :
    Primitive (pullback f P r) (fun z => accum em C h ⟨_,r z⟩) := by
  refine ⟨Set.Subset.rfl,hv.cont.compose_all (accum_uniform em C h).cont r,fun z hz => ?_⟩
  exact (hv.deriv hz).compose_all em r (accum_deriv em C h (interval_acc em cd _) (hf _))

theorem substitution (h : Integrable f c d) (s : HasIntegral (pullback f P r) p.val q.val L) :
    L = accum em C h ⟨_,r q⟩ - accum em C h ⟨_,r p⟩ :=
  (accum_chain em C cd hf hv r h).increment em C (p := p) (q := q) s

include em C in
theorem substitution_ordered (s : HasIntegral (pullback f P r) p.val q.val L)
    (k : v p ≤ v q) : HasIntegral f (v p) (v q) L := by
  have h := integrable_cont em C cd.le Set.Subset.rfl hf
  rw [substitution em C cd hf hv r (p := p) (q := q) h s]
  exact accum_increment em C h (p := ⟨_,r p⟩) (q := ⟨_,r q⟩) k

include em C in
theorem substitution_reverse (s : HasIntegral (pullback f P r) p.val q.val L)
    (k : v q ≤ v p) : HasIntegral f (v q) (v p) (-L) := by
  have h := integrable_cont em C cd.le Set.Subset.rfl hf
  rw [substitution em C cd hf hv r (p := p) (q := q) h s,opp_diff]
  exact accum_increment em C h (p := ⟨_,r q⟩) (q := ⟨_,r p⟩) k

theorem substitution_cont (hp : Cont P) (k : p.val ≤ q.val) :
    let h := integrable_cont em C cd.le Set.Subset.rfl hf
    HasIntegral (pullback f P r) p.val q.val
      (accum em C h ⟨_,r q⟩ - accum em C h ⟨_,r p⟩) := by
  intro h
  obtain ⟨_,s⟩ := integrable_cont em C k (sub_closed p q) (pullback_cont hv.cont hp hf r)
  exact (substitution em C cd hf hv r (p := p) (q := q) h s) ▸ s

end

end TratadoAnalisis.Chapter22
