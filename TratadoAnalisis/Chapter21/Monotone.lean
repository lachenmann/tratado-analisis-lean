import TratadoAnalisis.Chapter21.Continuity

/-! §21.8. El cálculo telescópico para una malla regular sólo utiliza los extremos de las celdas. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def Increasing (f : RFun D) := ∀ p q : Point D, p.val ≤ q.val → f p ≤ f q
def Decreasing (f : RFun D) := ∀ p q : Point D, p.val ≤ q.val → f q ≤ f p

theorem Increasing.extrema (h : Increasing f) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    LocalExtrema f a b (f ⟨a,ha⟩) (f ⟨b,hb⟩) :=
  ⟨fun x hx => ⟨h _ x hx.1,h x _ hx.2⟩,
   fun _ k => k _ ⟨le_rfl,hab⟩,fun _ k => k _ ⟨hab,le_rfl⟩⟩

theorem Decreasing.extrema (h : Decreasing f) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    LocalExtrema f a b (f ⟨b,hb⟩) (f ⟨a,ha⟩) :=
  ⟨fun x hx => ⟨h x _ hx.2,h _ x hx.1⟩,
   fun _ k => k _ ⟨hab,le_rfl⟩,fun _ k => k _ ⟨le_rfl,hab⟩⟩

theorem Increasing.telescoping (h : Increasing f) (p : Partition a b)
    (reg : p.All (fun x y => y-x = r)) (sub : closedSegment a b ⊆ D) :
    ∃ l u, Darboux f p l u ∧
      u-l = (f ⟨b,sub ⟨p.lt.le,le_rfl⟩⟩ - f ⟨a,sub ⟨le_rfl,p.lt.le⟩⟩)*r := by
  induction p with
  | @leaf a b hab =>
    have k := h.extrema (sub (show a ∈ closedSegment a b from ⟨le_rfl,hab.le⟩))
      (sub (show b ∈ closedSegment a b from ⟨hab.le,le_rfl⟩)) hab.le
    refine ⟨_,_,.leaf hab k,?_⟩
    change b-a = r at reg
    rw [reg,times_comm (_ - _) r,times_minus,times_comm r,times_comm r]
  | join p q ip iq =>
    obtain ⟨l,u,hp,ep⟩ := ip reg.1 (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)
    obtain ⟨s,t,hq,eq⟩ := iq reg.2 (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub)
    refine ⟨_,_,hp.join hq,?_⟩
    rw [add_gap,ep,eq,← plus_times,plus_comm,sub_chain]

theorem integrable_increasing (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hf : Increasing f) :
    Integrable f a b := by
  rcases em (a = b) with e | e
  · subst b
    exact ⟨_,integral_singleton f (sub ⟨le_rfl,le_rfl⟩)⟩
  let x : Point D := ⟨a,sub ⟨le_rfl,hab⟩⟩
  let y : Point D := ⟨b,sub ⟨hab,le_rfl⟩⟩
  apply integrable_of_gap em C hab sub ⟨_,_,(hf.extrema x.property y.property hab).bounds⟩
  intro ε
  have k := (sub_nonneg_iff _ _).mpr (hf x y hab)
  obtain ⟨δ,hδ⟩ := small_factor k ε
  obtain ⟨p,fin,r,_,reg⟩ := fine_partition em C (lt_of_le_of_ne hab e) δ
  obtain ⟨l,u,h,e⟩ := hf.telescoping p reg sub
  obtain ⟨m,hm⟩ := p.mesh
  obtain ⟨z,w,he,hm'⟩ := p.pick reg hm.2
  have lt : r < δ.val := (hm'.symm.trans he) ▸ (hm.fine_iff δ).mp fin
  refine ⟨l,u,h.bracket,?_⟩
  rw [e]
  exact lt_of_le_of_lt (mul_left lt.le k) hδ

theorem integrable_decreasing (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hf : Decreasing f) :
    Integrable f a b := by
  have k : Increasing (fun p => -(f p)) := fun x y h => neg_anti_el (hf x y h)
  obtain ⟨l,hl⟩ := integrable_increasing em C hab sub k
  have w := hl.neg
  have e : (fun x => - -(f x)) = f := funext fun x => neg_neg_el _
  rw [e] at w
  exact ⟨_,w⟩

end

end TratadoAnalisis.Chapter21
