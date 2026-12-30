import TratadoAnalisis.Chapter21.Nodes

/-! §§21.3–4. La integral tiene el mismo valor si sólo se admiten las sumas extremas
de particiones estrictas. La brecha pequeña persiste al refinar. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def StrictGap (f : RFun D) (a b : El F) :=
  ∀ ε : Rad F, ∃ p : Partition a b, ∃ l u, Darboux f p l u ∧ u-l < ε.val

theorem darboux_criterion (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a < b)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    Integrable f a b ↔ StrictGap f a b := by
  constructor
  · rintro ⟨_,h⟩ ε
    obtain ⟨l,u,k,e⟩ := h.gap ε
    obtain ⟨p,i,j,q,x,y⟩ := k.optimal em C hab sub
    exact ⟨p,i,j,q,lt_of_le_of_lt (diff_mono y x) e⟩
  · intro h
    apply integrable_of_gap em C hab.le sub hb
    intro ε
    obtain ⟨p,l,u,q,e⟩ := h ε
    exact ⟨l,u,q.bracket,e⟩

theorem Darboux.persist (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b)
    {p q : Partition a b} (h : Darboux f p l u) (k : Darboux f q s t)
    (z : Refines q p) (e : u-l < r) : t-s < r :=
  lt_of_le_of_lt (diff_mono (h.refine em C sub hb k z).2 (h.refine em C sub hb k z).1) e

theorem strict_extrema (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a < b) (sub : closedSegment a b ⊆ D) :
    (∀ l ∈ lowerSums f a b, l ≤ L) ∧ (∀ u ∈ upperSums f a b, M ≤ u) ↔
    ∀ (p : Partition a b) (l u : El F), Darboux f p l u → l ≤ L ∧ M ≤ u := by
  constructor
  · exact fun h _ _ _ k => ⟨h.1 _ ⟨_,k.bracket⟩,h.2 _ ⟨_,k.bracket⟩⟩
  · intro h
    constructor
    · rintro l ⟨u,k⟩
      obtain ⟨p,i,j,q,x,_⟩ := k.optimal em C hab sub
      exact le_trans x (h p i j q).1
    · rintro u ⟨l,k⟩
      obtain ⟨p,i,j,q,_,y⟩ := k.optimal em C hab sub
      exact le_trans (h p i j q).2 y

theorem integral_error (em : ∀ p : Prop, p ∨ ¬p) {p : Partition a b}
    (h : HasIntegral f a b L) (k : Darboux f p l u) :
    0 ≤ L-l ∧ L-l ≤ u-l ∧ 0 ≤ u-L ∧ u-L ≤ u-l := by
  obtain ⟨x,y⟩ := h.trap em k.bracket
  exact ⟨(sub_nonneg_iff _ _).mpr x,diff_mono y le_rfl,
    (sub_nonneg_iff _ _).mpr y,diff_mono le_rfl x⟩

end

end TratadoAnalisis.Chapter21
