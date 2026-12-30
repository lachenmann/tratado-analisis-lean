import TratadoAnalisis.Chapter21.Examples

/-! §§21.1 y 21.6. Los árboles sirven de recorridos finitos. La relación de
refinamiento depende sólo de los nodos, con independencia de la parentización. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def Partition.Node {a b : El F} (p : Partition a b) (x : El F) : Prop :=
  match p with
  | @leaf _ y z _ => x = y ∨ x = z
  | join i j => i.Node x ∨ j.Node x

def Refines (q p : Partition a b) := ∀ x, p.Node x → q.Node x

theorem Partition.ends (p : Partition a b) : p.Node a ∧ p.Node b := by
  induction p with
  | leaf _ => exact ⟨Or.inl rfl,Or.inr rfl⟩
  | join _ _ h k => exact ⟨Or.inl h.1,Or.inr k.2⟩

theorem Partition.node_mem (p : Partition a b) (h : p.Node x) : x ∈ closedSegment a b := by
  induction p with
  | leaf k =>
    rcases h with e | e
    · rw [e]; exact ⟨le_rfl,k.le⟩
    · rw [e]; exact ⟨k.le,le_rfl⟩
  | join p q ih ik =>
    exact Or.elim h (fun t => seg_sub le_rfl q.lt.le (ih t)) (fun t => seg_sub p.lt.le le_rfl (ik t))

inductive Cut : {a c b : El F} → Partition a b → Partition a c → Partition c b → Prop
  | leaf {a c b : El F} (h : a < b) (ac : a < c) (cb : c < b) :
      Cut (.leaf h) (.leaf ac) (.leaf cb)
  | middle {a c b : El F} (p : Partition a c) (q : Partition c b) : Cut (p.join q) p q
  | left {a c d b : El F} {p : Partition a d} {q : Partition a c} {r : Partition c d}
      (h : Cut p q r) (s : Partition d b) : Cut (p.join s) q (r.join s)
  | right {a d c b : El F} (s : Partition a d) {p : Partition d b} {q : Partition d c}
      {r : Partition c b} (h : Cut p q r) : Cut (s.join p) (s.join q) r

theorem Partition.cut (p : Partition a b) (em : ∀ p : Prop, p ∨ ¬p) (ac : a < c) (cb : c < b) :
    ∃ q : Partition a c, ∃ r : Partition c b, Cut p q r := by
  induction p with
  | leaf h => exact ⟨_,_,.leaf h ac cb⟩
  | @join a d b p q ih ik =>
    rcases split_lt em c d with h | h
    · obtain ⟨_,_,k⟩ := ih ac h
      exact ⟨_,_,k.left q⟩
    rcases em (d = c) with e | e
    · subst c
      exact ⟨p,q,.middle p q⟩
    obtain ⟨_,_,k⟩ := ik (lt_of_le_of_ne h e) cb
    exact ⟨_,_,.right p k⟩

variable {p : Partition a b} {q : Partition a c} {w : Partition c b}

theorem Cut.nodes (h : Cut p q w) (x : El F) :
    (q.join w).Node x ↔ p.Node x ∨ x = c := by
  induction h with
  | leaf _ _ _ =>
    simp only [Partition.Node]
    constructor
    · rintro ((e|e)|(e|e))
      · exact Or.inl (Or.inl e)
      · exact Or.inr e
      · exact Or.inr e
      · exact Or.inl (Or.inr e)
    · rintro ((e|e)|e)
      · exact Or.inl (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl (Or.inr e)
  | @middle a c b p q =>
    exact ⟨Or.inl,fun k => k.elim id (fun e => e.symm ▸ Or.inl p.ends.2)⟩
  | left _ _ ih =>
    simp only [Partition.Node] at ih ⊢
    rw [← or_assoc, ih, or_assoc, @or_comm (x = _) _, ← or_assoc]
  | right _ _ ih =>
    simp only [Partition.Node] at ih ⊢
    rw [or_assoc, ih, ← or_assoc]

theorem Cut.width (h : Cut p q w) (k : p.All (fun x y => y-x ≤ m)) :
    q.All (fun x y => y-x ≤ m) ∧ w.All (fun x y => y-x ≤ m) := by
  induction h with
  | leaf _ ac cb => exact ⟨le_trans (diff_mono cb.le le_rfl) k,le_trans (diff_mono le_rfl ac.le) k⟩
  | middle _ _ => exact k
  | left _ _ ih => exact ⟨(ih k.1).1,(ih k.1).2,k.2⟩
  | right _ _ ih => exact ⟨⟨k.1,(ih k.2).1⟩,(ih k.2).2⟩

theorem common_refinement (em : ∀ p : Prop, p ∨ ¬p) (p r : Partition a b) :
    ∃ t : Partition a b, Refines t p ∧ Refines t r ∧ ∀ x, t.Node x ↔ p.Node x ∨ r.Node x := by
  suffices k : ∃ t : Partition a b, ∀ x, t.Node x ↔ p.Node x ∨ r.Node x by
    obtain ⟨t,h⟩ := k
    exact ⟨t,fun x k => (h x).mpr (Or.inl k),fun x k => (h x).mpr (Or.inr k),h⟩
  induction r with
  | leaf h =>
    refine ⟨p,fun x => ⟨Or.inl,?_⟩⟩
    rintro (t | e | e)
    · exact t
    · exact e.symm ▸ p.ends.1
    · exact e.symm ▸ p.ends.2
  | @join a c b i j ih ik =>
    obtain ⟨s,t,h⟩ := p.cut em i.lt j.lt
    obtain ⟨v,hv⟩ := ih s
    obtain ⟨z,hz⟩ := ik t
    refine ⟨v.join z,fun x => ?_⟩
    have tmp := h.nodes x
    have pc : x = c → i.Node x := fun e => e.symm ▸ i.ends.2
    simp only [Partition.Node,hv,hz] at tmp ⊢
    constructor
    · rintro ((u|u)|(u|u))
      · exact (tmp.mp (Or.inl u)).elim Or.inl (fun e => Or.inr (Or.inl (pc e)))
      · exact Or.inr (Or.inl u)
      · exact (tmp.mp (Or.inr u)).elim Or.inl (fun e => Or.inr (Or.inl (pc e)))
      · exact Or.inr (Or.inr u)
    · rintro (u|u|u)
      · exact (tmp.mpr (Or.inl u)).elim (fun e => Or.inl (Or.inl e))
          (fun e => Or.inr (Or.inl e))
      · exact Or.inl (Or.inr u)
      · exact Or.inr (Or.inr u)

theorem Cut.inherited (h : Cut p q w) {i : Partition a c} {j : Partition c b}
    (sub : Refines p (i.join j)) : Refines q i ∧ Refines w j := by
  constructor
  · intro x hx
    have t := (h.nodes x).mpr (Or.inl (sub x (Or.inl hx)))
    rcases t with v | v
    · exact v
    have e := le_antisymm (i.node_mem hx).2 (w.node_mem v).1
    exact e.symm ▸ q.ends.2
  · intro x hx
    have t := (h.nodes x).mpr (Or.inl (sub x (Or.inr hx)))
    rcases t with v | v
    · have e := le_antisymm (q.node_mem v).2 (j.node_mem hx).1
      exact e ▸ w.ends.1
    · exact v

end

end TratadoAnalisis.Chapter21
