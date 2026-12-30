import TratadoAnalisis.Chapter20.Lagrange
import TratadoAnalisis.Chapter21.Intervals

/-! §22.3. Encierro de los incrementos y regla de Newton–Leibniz. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {f : RFun D} {g : RFun (closedSegment a b)}

def Primitive (f : RFun D) (g : RFun (closedSegment a b)) :=
  ∃ sub : closedSegment a b ⊆ D, Cont g ∧ ∀ p : Point (closedSegment a b),
    p.val ∈ Chapter15.segment a b → Deriv g p (f ⟨_, sub p.property⟩)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem primitive_bracket (h : Primitive f g) {s t l u : El F}
    (br : Bracket f s t l u) (hs : s ∈ closedSegment a b) (ht : t ∈ closedSegment a b) :
    l ≤ g ⟨t,ht⟩ - g ⟨s,hs⟩ ∧ g ⟨t,ht⟩ - g ⟨s,hs⟩ ≤ u := by
  obtain ⟨sub,hc,hd⟩ := h
  induction br with
  | @cell x y m n hxy bounds =>
    rcases split_lt em x y with k|k
    · obtain ⟨p,hp,d,hd',e⟩ := mean_increment em C hc
        (fun q hq => ⟨_,hd q hq⟩) (u := ⟨x,hs⟩) (v := ⟨y,ht⟩) k
      have eq := hd'.unique em (hd p (sub_segment hp))
      have z := bounds ⟨_, sub p.property⟩ (segment_sub hp)
      have w := ((sub_pos_iff _ _).mpr k).le
      rw [e, eq]
      exact ⟨mul_le_el z.1 w, mul_le_el z.2 w⟩
    · have eq := le_antisymm hxy k
      subst y
      rw [sub_same, sub_same, times_zero, times_zero]
      exact ⟨le_rfl,le_rfl⟩
  | @join x y z i j r q left right ih ik =>
    have hy : y ∈ closedSegment a b :=
      ⟨le_trans hs.1 left.order, le_trans right.order ht.2⟩
    obtain ⟨e₁,e₂⟩ := ih hs hy
    obtain ⟨e₃,e₄⟩ := ik hy ht
    have eq := sub_chain (g ⟨z,ht⟩) (g ⟨y,hy⟩) (g ⟨x,hs⟩)
    rw [plus_comm] at eq
    rw [← eq]
    exact ⟨add_le_add_el e₁ e₃,add_le_add_el e₂ e₄⟩

theorem newton_leibniz (hi : Integrable f a b) (hc : Cont g)
    (hd : ∀ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b →
      Deriv g p (f ⟨_, (integral_spec em hi).domain p.property⟩)) (hab : a ≤ b) :
    HasIntegral f a b (g ⟨b,hab,le_rfl⟩ - g ⟨a,le_rfl,hab⟩) := by
  have k := integral_spec em hi
  have h : Primitive f g := ⟨k.domain,hc,hd⟩
  exact (k.determine em (fun _ _ br =>
    primitive_bracket em C h br (lo hab).property (Chapter20.hi hab).property)) ▸ k

end

end TratadoAnalisis.Chapter22
