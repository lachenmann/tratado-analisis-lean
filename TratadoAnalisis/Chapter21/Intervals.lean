import TratadoAnalisis.Chapter21.Algebra

/-! §21.6. Intervalos contiguos, restricciones y extremos coincidentes. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

theorem integral_singleton (f : RFun D) (ha : a ∈ D) : HasIntegral f a a 0 := by
  have sub : closedSegment a a ⊆ D := fun _ hx => (le_antisymm hx.1 hx.2) ▸ ha
  have h : ∀ p : Point D, p.val ∈ closedSegment a a → f p = f ⟨a,ha⟩ :=
    fun _ hx => congrArg f (Subtype.ext (le_antisymm hx.2 hx.1))
  have t := exact_constant le_rfl sub h
  rwa [sub_same,times_zero] at t

theorem Bracket.congr {g : RFun A} (p : Bracket f a b l u)
    (h : ∀ x : Point A, x.val ∈ closedSegment a b → ∃ y : Point D, y.val = x.val ∧ f y = g x) :
    Bracket g a b l u := by
  induction p with
  | cell hab q =>
    refine .cell hab fun x hx => ?_
    obtain ⟨y,e,r⟩ := h x hx
    rw [← r]
    exact q y (e.symm ▸ hx)
  | join p q ip iq =>
    exact (ip (fun x hx => h x (seg_sub le_rfl q.order hx))).join
      (iq fun x hx => h x (seg_sub p.order le_rfl hx))

theorem HasIntegral.congr {g : RFun A} (h : HasIntegral f a b L)
    (sub : closedSegment a b ⊆ A)
    (eq : ∀ x : Point A, ∀ hx : x.val ∈ closedSegment a b,
      f ⟨x.val,h.domain hx⟩ = g x) : HasIntegral g a b L := by
  obtain ⟨m,n,p⟩ := h.bounded
  refine ⟨h.order,sub,⟨m,n,fun x hx => ?_⟩,fun ε => ?_⟩
  · rw [← eq x hx]
    exact p _ hx
  obtain ⟨i,j,q,w⟩ := h.approx ε
  exact ⟨i,j,q.congr (fun x hx => ⟨_,rfl,eq x hx⟩),w⟩

theorem HasIntegral.restrict (h : HasIntegral f a b L)
    (s : A ⊆ D) (r : closedSegment a b ⊆ A) :
    HasIntegral (restrictFun f s) a b L := h.congr r fun _ _ => rfl

theorem segment_either (h : x ∈ closedSegment a b) (c : El F) :
    x ∈ closedSegment a c ∨ x ∈ closedSegment c b := by
  rcases comparable x c with t | t
  · exact Or.inl ⟨h.1,t⟩
  · exact Or.inr ⟨t,h.2⟩

theorem BoundedOn.join (h : BoundedOn f a c) (k : BoundedOn f c b) : BoundedOn f a b := by
  obtain ⟨l,u,p⟩ := h
  obtain ⟨s,t,q⟩ := k
  have low : ∃ m, m ≤ l ∧ m ≤ s := by
    rcases comparable l s with r | r
    · exact ⟨_,le_rfl,r⟩
    · exact ⟨_,r,le_rfl⟩
  have high : ∃ n, u ≤ n ∧ t ≤ n := by
    rcases comparable u t with r | r
    · exact ⟨_,r,le_rfl⟩
    · exact ⟨_,le_rfl,r⟩
  obtain ⟨m,ml,ms⟩ := low
  obtain ⟨n,un,tn⟩ := high
  refine ⟨m,n,fun x hx => ?_⟩
  rcases segment_either hx c with y | y
  · exact ⟨le_trans ml (p x y).1,le_trans (p x y).2 un⟩
  · exact ⟨le_trans ms (q x y).1,le_trans (q x y).2 tn⟩

theorem HasIntegral.join (h : HasIntegral f a c L) (k : HasIntegral f c b M) :
    HasIntegral f a b (L+M) := by
  refine ⟨le_trans h.order k.order,fun _ hx => (segment_either hx c).elim
    (fun t => h.domain t) (fun t => k.domain t),h.bounded.join k.bounded,fun ε => ?_⟩
  obtain ⟨l,u,p,hl,hu,e⟩ := h.approx (halfRadius ε)
  obtain ⟨i,j,q,hi,hj,d⟩ := k.approx (halfRadius ε)
  refine ⟨_,_,p.join q,add_le_add_el hl hi,add_le_add_el hu hj,?_⟩
  rw [add_gap]
  exact sum_small (ε := ε) e d

theorem Gap.cut (h : Gap f a b) (sub : closedSegment a b ⊆ D)
    (hc : c ∈ closedSegment a b) : Gap f a c ∧ Gap f c b := by
  have both (ε : Rad F) : (∃ i j, Bracket f a c i j ∧ j-i < ε.val) ∧
      (∃ s t, Bracket f c b s t ∧ t-s < ε.val) := by
    obtain ⟨l,u,p,e⟩ := h ε
    obtain ⟨i,j,s,t,q,w,rfl,rfl⟩ := p.cut hc
    rw [add_gap] at e
    have x := (sub_nonneg_iff _ _).mpr (q.cross q (Set.Subset.trans (seg_sub le_rfl hc.2) sub))
    have y := (sub_nonneg_iff _ _).mpr (w.cross w (Set.Subset.trans (seg_sub hc.1 le_rfl) sub))
    refine ⟨⟨_,_,q,lt_of_le_of_lt (add_bound _ y) e⟩,_,_,w,?_⟩
    rw [plus_comm] at e
    exact lt_of_le_of_lt (add_bound _ x) e
  exact ⟨fun ε => (both ε).1,fun ε => (both ε).2⟩

theorem HasIntegral.split (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (C : Complete F) (hc : c ∈ closedSegment a b) :
    ∃ s t, HasIntegral f a c s ∧ HasIntegral f c b t ∧ L = s+t := by
  obtain ⟨p,q⟩ := h.gap.cut h.domain hc
  obtain ⟨s,hs⟩ := integrable_of_gap em C hc.1 (Set.Subset.trans (seg_sub le_rfl hc.2) h.domain)
    (h.bounded.sub le_rfl hc.2) p
  obtain ⟨t,ht⟩ := integrable_of_gap em C hc.2 (Set.Subset.trans (seg_sub hc.1 le_rfl) h.domain)
    (h.bounded.sub hc.1 le_rfl) q
  exact ⟨s,t,hs,ht,h.unique em (hs.join ht)⟩

theorem integrable_split (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hc : c ∈ closedSegment a b) :
    Integrable f a b ↔ Integrable f a c ∧ Integrable f c b := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,p,q,_⟩ := h.split em C hc
    exact ⟨⟨_,p⟩,_,q⟩
  · rintro ⟨⟨_,p⟩,_,q⟩
    exact ⟨_,p.join q⟩

theorem Integrable.subsegment (h : Integrable f a b) (em : ∀ p : Prop, p ∨ ¬p)
    (C : Complete F) (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) : Integrable f c d :=
  ((integrable_split em C (a := c) (b := b) (c := d) ⟨cd,db⟩).mp
    ((integrable_split em C (c := c) ⟨ac,le_trans cd db⟩).mp h).2).1

/-- Valor por unicidad en el portador. La prueba de integrabilidad es obligatoria. -/
theorem integral_rule (em : ∀ p : Prop, p ∨ ¬p) (h : Integrable f a b) :
    ∃! v, v ∈ F.S ∧ ∃ x : El F, x.val = v ∧ HasIntegral f a b x := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x.val,⟨x.mem,x,rfl,hx⟩,?_⟩
  rintro _ ⟨_,y,rfl,hy⟩
  exact congrArg El.val (hy.unique em hx)

def integral (em : ∀ p : Prop, p ∨ ¬p) (h : Integrable f a b) : El F :=
  out F _ (integral_rule em h)

theorem integral_spec (em : ∀ p : Prop, p ∨ ¬p) (h : Integrable f a b) :
    HasIntegral f a b (integral em h) := by
  obtain ⟨x,e,k⟩ := (output_spec (integral_rule em h)).2
  exact (show x = integral em h from El.ext e) ▸ k

end

end TratadoAnalisis.Chapter21
