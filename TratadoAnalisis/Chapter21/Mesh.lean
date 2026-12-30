import TratadoAnalisis.Chapter21.Comparison

/-! §21.9.6. Cada corte interior aporta a lo sumo la oscilación global por la malla. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def Partition.joints {a b : El F} (p : Partition a b) : Nat :=
  match p with
  | leaf _ => 0
  | join i j => i.joints + j.joints + 1

def Partition.cells (p : Partition a b) := p.joints+1

theorem Partition.cells_join (p : Partition a c) (q : Partition c b) :
    (p.join q).cells = p.cells + q.cells := by
  simp only [cells,joints]
  omega

theorem mesh_inherit (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {p q : Partition a b} (P : Darboux f p l u) (Q : Darboux f q s t)
    (sub : closedSegment a b ⊆ D) (hf : Controls f a b m M)
    (fin : p.All (fun a b => b-a ≤ r)) (hr : 0 ≤ r) :
    u-l ≤ (t-s) + (M-m)*num F q.joints*r := by
  induction Q generalizing l u with
  | leaf h k =>
    obtain ⟨e,d⟩ := P.global k.bounds
    rw [Partition.joints,num_zero,times_zero,zero_times,plus_zero]
    exact diff_mono d e
  | @join a c b i j s t v w A B ih ik =>
    obtain ⟨x,y,h⟩ := p.cut em v.lt w.lt
    have sx := Set.Subset.trans (seg_sub (a := a) le_rfl w.lt.le) sub
    have sy := Set.Subset.trans (seg_sub v.lt.le (b := b) le_rfl) sub
    have hx := hf.sub le_rfl w.lt.le
    have hy := hf.sub v.lt.le le_rfl
    obtain ⟨_,_,X⟩ := darboux_exists em C x sx ⟨_,_,hx⟩
    obtain ⟨_,_,Y⟩ := darboux_exists em C y sy ⟨_,_,hy⟩
    have d := h.gap P X Y sub hf fin hr
    have z := add_le_add_el (ih X sx hx (h.width fin).1) (ik Y sy hy (h.width fin).2)
    rw [plus_four] at z
    refine le_trans d (le_trans (add_le_add_el z le_rfl) ?_)
    rw [add_gap,Partition.joints,num_add,num_add,num_one,times_plus,times_plus,
      times_one,plus_times,plus_times,plus_assoc ((j-i)+(t-s))]

theorem gap_by_mesh (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {p q : Partition a b} (P : Darboux f p l u) (Q : Darboux f q s t)
    (sub : closedSegment a b ⊆ D) (hf : Controls f a b m M)
    (mesh : Mesh p r) :
    0 ≤ u-l ∧ u-l ≤ (t-s) + (M-m)*num F q.cells*r := by
  obtain ⟨x,y,k,e⟩ := p.pick p.widths.1 mesh.2
  have hr : 0 ≤ r := e ▸ k.le
  have ha : a ∈ closedSegment a b := ⟨le_rfl,p.lt.le⟩
  have h := hf ⟨a,sub ha⟩ ha
  have z := (sub_nonneg_iff _ _).mpr (le_trans h.1 h.2)
  exact ⟨P.nonnegative sub,le_trans (mesh_inherit em C P Q sub hf mesh.1 hr)
    (add_le_add_el le_rfl (mul_le_el (mul_left ((num_le F _ _).mp (Nat.le_succ _)) z) hr))⟩

theorem Bracket.zero (h : Bracket f a b l u) (e : a = b) : l = 0 ∧ u = 0 := by
  induction h with
  | cell _ _ =>
    rw [e,sub_same,times_zero,times_zero]
    exact ⟨rfl,rfl⟩
  | join h k ih ik =>
    have ac := le_antisymm h.order (le_trans k.order (le_of_eq e.symm))
    obtain ⟨rfl,rfl⟩ := ih ac
    obtain ⟨rfl,rfl⟩ := ik (ac.symm.trans e)
    exact ⟨zero_plus _,zero_plus _⟩

/-- Las cotas auxiliares de una suma se pueden sustituir por los extremos
exactos. Se suprimen las celdas de longitud nula durante el recorrido. -/
theorem Bracket.optimal (h : Bracket f a b l u) (em : ∀ p : Prop, p ∨ ¬p)
    (C : Complete F) (hab : a < b) (sub : closedSegment a b ⊆ D) :
    ∃ p : Partition a b, ∃ i j, Darboux f p i j ∧ l ≤ i ∧ j ≤ u := by
  induction h with
  | cell _ k =>
    obtain ⟨i,j,v⟩ := darboux_exists em C (.leaf hab) sub ⟨_,_,k⟩
    exact ⟨_,i,j,v,v.global k⟩
  | @join a c b l u s t h k ih ik =>
    rcases em (a = c) with e | e
    · subst c
      obtain ⟨rfl,rfl⟩ := h.zero rfl
      rw [zero_plus,zero_plus]
      exact ik hab sub
    rcases em (c = b) with d | d
    · subst c
      obtain ⟨rfl,rfl⟩ := k.zero rfl
      rw [plus_zero,plus_zero]
      exact ih hab sub
    obtain ⟨_,_,_,p,x,y⟩ := ih (lt_of_le_of_ne h.order e) (Set.Subset.trans (seg_sub le_rfl k.order) sub)
    obtain ⟨_,_,_,q,z,w⟩ := ik (lt_of_le_of_ne k.order d) (Set.Subset.trans (seg_sub h.order le_rfl) sub)
    exact ⟨_,_,_,p.join q,add_le_add_el x z,add_le_add_el y w⟩

theorem HasIntegral.fine_gap (h : HasIntegral f a b L)
    (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a < b) (ε : Rad F) :
    ∃ δ : Rad F, ∀ (p : Partition a b) (l u : El F), Fine p δ → Darboux f p l u → u-l < ε.val := by
  obtain ⟨m,M,hf⟩ := h.bounded
  obtain ⟨l,u,k,e⟩ := h.gap (halfRadius ε)
  obtain ⟨q,s,t,Q,w,z⟩ := k.optimal em C hab h.domain
  have ha : a ∈ closedSegment a b := ⟨le_rfl,h.order⟩
  have x := hf ⟨a,h.domain ha⟩ ha
  have y := (sub_nonneg_iff _ _).mpr (le_trans x.1 x.2)
  have nn := product_nn y (numeral_pos F q.joints).le
  obtain ⟨δ,d⟩ := small_factor nn (halfRadius ε)
  refine ⟨δ,fun p i j fin P => ?_⟩
  obtain ⟨r,mesh⟩ := p.mesh
  have estimate := (gap_by_mesh em C P Q h.domain hf mesh).2
  exact lt_of_le_of_lt estimate (sum_small (ε := ε) (lt_of_le_of_lt (diff_mono z w) e)
    (lt_of_le_of_lt (mul_left ((mesh.fine_iff δ).mp fin).le nn) d))

end

end TratadoAnalisis.Chapter21
