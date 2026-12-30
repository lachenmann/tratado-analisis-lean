import TratadoAnalisis.Chapter20.Fermat

/-! §20.2. Rolle por Weierstrass y Fermat. Las hipótesis de derivabilidad son puntuales. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def InteriorDiff (f : RFun (closedSegment a b)) :=
  ∀ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b → ∃ d, Deriv f p d

def lo (h : a ≤ b) : Point (closedSegment a b) := ⟨a, le_rfl, h⟩
def hi (h : a ≤ b) : Point (closedSegment a b) := ⟨b, h, le_rfl⟩

theorem sub_segment {u v : Point (closedSegment a b)}
    (hx : c ∈ Chapter15.segment u.val v.val) : c ∈ Chapter15.segment a b :=
  ⟨lt_of_le_of_lt u.property.1 hx.1, lt_of_lt_of_le hx.2 v.property.2⟩

theorem sub_closed (u v : Point (closedSegment a b)) :
    closedSegment u.val v.val ⊆ closedSegment a b :=
  fun _ h => ⟨le_trans u.property.1 h.1, le_trans h.2 v.property.2⟩

theorem left_point (k : a ≤ b) {x : Point (closedSegment a b)} (e : x.val = a) : x = lo k :=
  Subtype.ext e

theorem right_point (k : a ≤ b) {x : Point (closedSegment a b)} (e : x.val = b) : x = hi k :=
  Subtype.ext e

theorem interior_of_ne {f : RFun (closedSegment a b)} (k : a ≤ b)
    (eq : f (lo k) = f (hi k)) {x : Point (closedSegment a b)}
    (ne : f x ≠ f (lo k)) : x.val ∈ Chapter15.segment a b :=
  ⟨lt_of_le_of_ne x.property.1 (fun h => ne (congrArg f (left_point k h.symm))),
    lt_of_le_of_ne x.property.2 (fun h => ne ((congrArg f (right_point k h)).trans eq.symm))⟩

theorem restrict_cont {f : RFun D} (sub : E ⊆ D)
    (h : ∀ x : Point D, x.val ∈ E → ContAt f x) : Cont (restrictFun f sub) :=
  fun x => (h ⟨_, sub x.property⟩ x.property).restrict sub x.property

theorem restrict_diff {f : RFun D} (sub : closedSegment a b ⊆ D)
    (h : ∀ x : Point D, x.val ∈ Chapter15.segment a b → ∃ d, Deriv f x d) :
    InteriorDiff (restrictFun f sub) := by
  intro x hx
  obtain ⟨d, hd⟩ := h ⟨_, sub x.property⟩ hx
  exact ⟨d, hd.restrict sub x.property (segment_acc hx)⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {f : RFun (closedSegment a b)}

include em in
theorem recover_deriv {g : RFun D} (sub : closedSegment a b ⊆ D)
    (hg : ∀ x : Point D, x.val ∈ Chapter15.segment a b → ∃ d, Deriv g x d)
    {p : Point (closedSegment a b)} (hp : p.val ∈ Chapter15.segment a b)
    (hd : Deriv (restrictFun g sub) p d) : Deriv g ⟨_, sub p.property⟩ d := by
  obtain ⟨t, ht⟩ := hg ⟨_, sub p.property⟩ hp
  have e : t = d := (ht.restrict sub p.property (segment_acc hp)).unique em hd
  exact e ▸ ht

include em C

theorem nonconstant_interior_extreme (h : a < b) (hf : Cont f)
    (e : f (lo h.le) = f (hi h.le)) (ne : ∃ y, f y ≠ f (lo h.le)) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧ GlobalExtreme f p := by
  obtain ⟨p, q, he⟩ := weierstrass_segment em C h.le hf
  obtain ⟨y, hy⟩ := ne
  rcases comparable (f y) (f (lo h.le)) with l | l
  · have t := lt_of_le_of_lt (he y).1 (lt_of_le_of_ne l hy)
    exact ⟨p, interior_of_ne h.le e (ne_of_lt t), Or.inl fun x => (he x).1⟩
  · have t := lt_of_lt_of_le (lt_of_le_of_ne l hy.symm) (he y).2
    exact ⟨q, interior_of_ne h.le e (ne_of_gt t), Or.inr fun x => (he x).2⟩

theorem interior_extreme (h : a < b) (hf : Cont f) (e : f (lo h.le) = f (hi h.le)) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧ GlobalExtreme f p := by
  rcases em (∃ y, f y ≠ f (lo h.le)) with ne | ne
  · exact nonconstant_interior_extreme em C h hf e ne
  have eq : ∀ y, f y = f (lo h.le) := fun y => recover_prop em (fun k => ne ⟨y, k⟩)
  obtain ⟨z, u, v⟩ := between_el h
  let p : Point (closedSegment a b) := ⟨z, u.le, v.le⟩
  exact ⟨p, ⟨u, v⟩, Or.inl fun x => le_of_eq ((eq p).trans (eq x).symm)⟩

theorem rolle (h : a < b) (hf : Cont f) (hd : InteriorDiff f)
    (e : f (lo h.le) = f (hi h.le)) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧ Deriv f p 0 := by
  obtain ⟨p, hp, ep⟩ := interior_extreme em C h hf e
  obtain ⟨t, ht⟩ := hd p hp
  exact ⟨p, hp, fermat_segment em hp ht ep ▸ ht⟩

theorem rolle_zeros (h : a < b) (hf : Cont f) (hd : InteriorDiff f)
    (l : f (lo h.le) = 0) (r : f (hi h.le) = 0) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧ Deriv f p 0 :=
  rolle em C h hf hd (l.trans r.symm)

theorem rolle_sub {g : RFun D} {u v : Point D} (h : u.val < v.val)
    (sub : closedSegment u.val v.val ⊆ D)
    (hc : ∀ x : Point D, x.val ∈ closedSegment u.val v.val → ContAt g x)
    (hd : ∀ x : Point D, x.val ∈ Chapter15.segment u.val v.val → ∃ d, Deriv g x d)
    (e : g u = g v) :
    ∃ p : Point D, p.val ∈ Chapter15.segment u.val v.val ∧ Deriv g p 0 := by
  obtain ⟨p, hp, t⟩ := rolle em C h (restrict_cont sub hc) (restrict_diff sub hd) e
  exact ⟨⟨_, sub p.property⟩, hp, recover_deriv em sub hd hp t⟩

end

end TratadoAnalisis.Chapter20
