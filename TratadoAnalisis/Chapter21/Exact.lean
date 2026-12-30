import TratadoAnalisis.Chapter21.Partitions

/-! §§21.2–3. Ínfimo y supremo en cada celda. Las sumas extremas son
óptimas para una partición dada. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

structure LocalExtrema (f : RFun D) (a b m M : El F) : Prop where
  bounds : Controls f a b m M
  inf : ∀ r, (∀ x : Point D, x.val ∈ closedSegment a b → r ≤ f x) → r ≤ m
  sup : ∀ r, (∀ x : Point D, x.val ∈ closedSegment a b → f x ≤ r) → M ≤ r

theorem local_extrema (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a ≤ b)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    ∃ m M, LocalExtrema f a b m M := by
  obtain ⟨l,u,p⟩ := hb
  let S : Set (El F) := {y | ∃ x : Point D, x.val ∈ closedSegment a b ∧ f x = y}
  have hp : a ∈ closedSegment a b := ⟨le_rfl,hab⟩
  have h : f ⟨a,sub hp⟩ ∈ S := ⟨_,hp,rfl⟩
  obtain ⟨m,hm,hi⟩ := exists_inf em C (K := S) ⟨_,h⟩
    ⟨l,by rintro _ ⟨x,hx,rfl⟩; exact (p x hx).1⟩
  obtain ⟨M,hM,hs⟩ := exists_sup C (b := u) h (by rintro _ ⟨x,hx,rfl⟩; exact (p x hx).2)
  refine ⟨m,M,fun x hx => ⟨hm _ ⟨x,hx,rfl⟩,hM _ ⟨x,hx,rfl⟩⟩,?_,?_⟩
  · intro r hr
    apply hi
    rintro _ ⟨x,hx,rfl⟩
    exact hr x hx
  · intro r hr
    apply hs
    rintro _ ⟨x,hx,rfl⟩
    exact hr x hx

theorem LocalExtrema.mono (h : LocalExtrema f a b m M)
    (k : LocalExtrema f c d l u) (ac : a ≤ c) (db : d ≤ b) : m ≤ l ∧ u ≤ M :=
  ⟨k.inf m (fun x hx => (h.bounds.sub ac db x hx).1),
    k.sup M (fun x hx => (h.bounds.sub ac db x hx).2)⟩

inductive Darboux (f : RFun D) : {a b : El F} → Partition a b → El F → El F → Prop
  | leaf {a b m M : El F} (h : a < b) (p : LocalExtrema f a b m M) :
      Darboux f (.leaf h) (m*(b-a)) (M*(b-a))
  | join {a c b l u s t : El F} {p : Partition a c} {q : Partition c b}
      (h : Darboux f p l u) (k : Darboux f q s t) :
      Darboux f (p.join q) (l+s) (u+t)

theorem darboux_exists (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (p : Partition a b)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    ∃ l u, Darboux f p l u := by
  induction p with
  | leaf h =>
    obtain ⟨_,_,q⟩ := local_extrema em C h.le sub hb
    exact ⟨_,_,.leaf h q⟩
  | join p q ip iq =>
    obtain ⟨_,_,x⟩ := ip (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub) (hb.sub le_rfl q.lt.le)
    obtain ⟨_,_,y⟩ := iq (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub) (hb.sub p.lt.le le_rfl)
    exact ⟨_,_,x.join y⟩

variable {p : Partition a b}

theorem Darboux.bracket (h : Darboux f p l u) : Bracket f a b l u := by
  induction h with
  | leaf h k => exact .cell h.le k.bounds
  | join _ _ ip iq => exact ip.join iq

theorem Darboux.mono (h : Darboux f p l u) (k : Darboux g p s t)
    (le : ∀ x : Point D, x.val ∈ closedSegment a b → f x ≤ g x) : l ≤ s ∧ u ≤ t := by
  induction h generalizing s t with
  | leaf h q =>
    cases k with
    | leaf _ w =>
      have e := (sub_nonneg_iff _ _).mpr h.le
      exact ⟨mul_le_el (w.inf _ (fun x hx => le_trans (q.bounds x hx).1 (le x hx))) e,
        mul_le_el (q.sup _ (fun x hx => le_trans (le x hx) (w.bounds x hx).2)) e⟩
  | join h k' ih ik =>
    cases k with
    | join v w =>
      obtain ⟨r,s⟩ := ih v (fun x hx => le x (seg_sub le_rfl k'.bracket.order hx))
      obtain ⟨t,u⟩ := ik w (fun x hx => le x (seg_sub h.bracket.order le_rfl hx))
      exact ⟨add_le_add_el r t,add_le_add_el s u⟩

theorem Darboux.unique (h : Darboux f p l u) (k : Darboux f p s t) : l = s ∧ u = t := by
  obtain ⟨x,y⟩ := h.mono k (fun _ _ => le_rfl)
  obtain ⟨z,w⟩ := k.mono h (fun _ _ => le_rfl)
  exact ⟨le_antisymm x z,le_antisymm y w⟩

theorem Darboux.global (h : Darboux f p l u) (k : Controls f a b m M) :
    m*(b-a) ≤ l ∧ u ≤ M*(b-a) := by
  induction h with
  | leaf h q =>
    have e := (sub_nonneg_iff _ _).mpr h.le
    exact ⟨mul_le_el (q.inf m (fun x hx => (k x hx).1)) e,
      mul_le_el (q.sup M (fun x hx => (k x hx).2)) e⟩
  | join h k' ih ik =>
    obtain ⟨r,s⟩ := ih (k.sub le_rfl k'.bracket.order)
    obtain ⟨t,u⟩ := ik (k.sub h.bracket.order le_rfl)
    have z := add_le_add_el r t
    have w := add_le_add_el s u
    rw [sum_width] at z w
    exact ⟨z,w⟩

end

end TratadoAnalisis.Chapter21
