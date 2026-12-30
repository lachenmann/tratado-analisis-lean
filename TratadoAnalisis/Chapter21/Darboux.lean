import TratadoAnalisis.Chapter21.Core

/-! §§21.2–4. Comparación, integrales extremas y criterio de Darboux. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

theorem Bracket.tighten (h : Bracket f a b l u) (k : Bracket f a b s t) :
    ∃ i j, Bracket f a b i j ∧ l ≤ i ∧ s ≤ i ∧ j ≤ u ∧ j ≤ t := by
  refine overlay (f := f) (g := f)
    (fun a b l u s t => ∃ i j, Bracket f a b i j ∧ l ≤ i ∧ s ≤ i ∧ j ≤ u ∧ j ≤ t) ?_ ?_ h k
  · intro a b l u s t hab p q
    have low : ∃ i, l ≤ i ∧ s ≤ i ∧ ∀ x : Point D, x.val ∈ closedSegment a b → i ≤ f x := by
      rcases comparable l s with h | h
      · exact ⟨s, h, le_rfl, fun x hx => (q x hx).1⟩
      · exact ⟨l, le_rfl, h, fun x hx => (p x hx).1⟩
    have high : ∃ j, j ≤ u ∧ j ≤ t ∧ ∀ x : Point D, x.val ∈ closedSegment a b → f x ≤ j := by
      rcases comparable u t with h | h
      · exact ⟨u, le_rfl, h, fun x hx => (p x hx).2⟩
      · exact ⟨t, h, le_rfl, fun x hx => (q x hx).2⟩
    obtain ⟨i, h1, h2, hi⟩ := low
    obtain ⟨j, h3, h4, hj⟩ := high
    have w := (sub_nonneg_iff _ _).mpr hab
    exact ⟨_, _, .cell (m := i) (M := j) hab (fun x hx => ⟨hi x hx,hj x hx⟩),
      mul_le_el h1 w, mul_le_el h2 w, mul_le_el h3 w, mul_le_el h4 w⟩
  · rintro a c b l u s t i j k p _ _ ⟨_,_,h,h1,h2,h3,h4⟩ ⟨_,_,v,v1,v2,v3,v4⟩
    exact ⟨_, _, h.join v, add_le_add_el h1 v1, add_le_add_el h2 v2,
      add_le_add_el h3 v3, add_le_add_el h4 v4⟩

def lowerSums (f : RFun D) (a b : El F) : Set (El F) := {l | ∃ u, Bracket f a b l u}
def upperSums (f : RFun D) (a b : El F) : Set (El F) := {u | ∃ l, Bracket f a b l u}

def LowerIntegral (f : RFun D) (a b L : El F) :=
  (∀ l ∈ lowerSums f a b, l ≤ L) ∧ ∀ x, (∀ l ∈ lowerSums f a b, l ≤ x) → L ≤ x

def UpperIntegral (f : RFun D) (a b M : El F) :=
  (∀ u ∈ upperSums f a b, M ≤ u) ∧ ∀ x, (∀ u ∈ upperSums f a b, x ≤ u) → x ≤ M

theorem darboux_bounds (p : Bracket f a b l u) (sub : closedSegment a b ⊆ D)
    (h : LowerIntegral f a b L) (k : UpperIntegral f a b M) : l ≤ L ∧ L ≤ M ∧ M ≤ u := by
  refine ⟨h.1 _ ⟨_,p⟩, h.2 _ ?_, k.1 _ ⟨_,p⟩⟩
  rintro _ ⟨_,q⟩
  exact k.2 _ fun _ ⟨_,r⟩ => q.cross r sub

theorem darboux_extrema (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    ∃ L M, LowerIntegral f a b L ∧ UpperIntegral f a b M ∧ L ≤ M := by
  obtain ⟨m,n,h⟩ := hb
  have p := Bracket.cell hab h
  have l : m*(b-a) ∈ lowerSums f a b := ⟨_,p⟩
  have u : n*(b-a) ∈ upperSums f a b := ⟨_,p⟩
  obtain ⟨L,hL⟩ := exists_sup C (b := n*(b-a)) l (fun _ ⟨_,q⟩ => q.cross p sub)
  obtain ⟨M,hM⟩ := exists_inf em C (K := upperSums f a b) ⟨_,u⟩
    ⟨m*(b-a),fun _ ⟨_,q⟩ => p.cross q sub⟩
  exact ⟨L,M,hL,hM,(darboux_bounds p sub hL hM).2.1⟩

theorem darboux_approx (em : ∀ p : Prop, p ∨ ¬p)
    (h : LowerIntegral f a b L) (k : UpperIntegral f a b M) (ε : Rad F) :
    ∃ l u, Bracket f a b l u ∧ L - ε.val < l ∧ u < M + ε.val := by
  obtain ⟨l, ⟨u,p⟩, hl⟩ := approach_sup em (A := lowerSums f a b) h.2 (sub_small L ε.property)
  have up : ∃ t ∈ upperSums f a b, t < M + ε.val := by
    apply recover_prop em
    intro bad
    exact not_lt_of_ge (k.2 _ fun t ht => le_of_no_lt em fun z => bad ⟨t,ht,z⟩)
      (lt_plus M ε.property)
  obtain ⟨t,⟨s,q⟩,ht⟩ := up
  obtain ⟨i,j,w,li,_,_,jt⟩ := p.tighten q
  exact ⟨i,j,w,lt_of_lt_of_le hl li,lt_of_le_of_lt jt ht⟩

theorem HasIntegral.gap (h : HasIntegral f a b L) : Gap f a b := by
  intro ε
  obtain ⟨l,u,q,_,_,e⟩ := h.approx ε
  exact ⟨l,u,q,e⟩

theorem le_by_radii (em : ∀ p : Prop, p ∨ ¬p)
    (h : ∀ ε : Rad F, x-y < ε.val) : x ≤ y :=
  le_of_no_lt em fun t => lt_irrefl _ (h ⟨x-y, (sub_pos_iff _ _).mpr t⟩)

theorem HasIntegral.trap (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (k : Bracket f a b l u) : l ≤ L ∧ L ≤ u := by
  constructor
  · apply le_by_radii em
    intro ε
    obtain ⟨i,j,p,hi,_,e⟩ := h.approx ε
    exact lt_of_le_of_lt (diff_mono (k.cross p h.domain) hi) e
  · apply le_by_radii em
    intro ε
    obtain ⟨i,j,p,_,hj,e⟩ := h.approx ε
    exact lt_of_le_of_lt (diff_mono hj (p.cross k h.domain)) e

theorem HasIntegral.bounds (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (hb : Controls f a b m n) : m*(b-a) ≤ L ∧ L ≤ n*(b-a) :=
  h.trap em (.cell h.order hb)

theorem HasIntegral.determine (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (k : ∀ ⦃l u⦄, Bracket f a b l u → l ≤ M ∧ M ≤ u) : L = M := by
  apply le_antisymm
  · apply le_by_radii em
    intro ε
    obtain ⟨i,j,p,_,hj,e⟩ := h.approx ε
    exact lt_of_le_of_lt (diff_mono hj (k p).1) e
  · apply le_by_radii em
    intro ε
    obtain ⟨i,j,p,hi,_,e⟩ := h.approx ε
    exact lt_of_le_of_lt (diff_mono (k p).2 hi) e

theorem HasIntegral.unique (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (k : HasIntegral f a b M) : L = M := h.determine em fun _ _ p => k.trap em p

theorem hasIntegral_iff (em : ∀ p : Prop, p ∨ ¬p) (hab : a ≤ b)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    HasIntegral f a b L ↔ LowerIntegral f a b L ∧ UpperIntegral f a b L := by
  constructor
  · intro h
    refine ⟨⟨fun _ ⟨_,p⟩ => (h.trap em p).1, fun x hx => le_by_radii em ?_⟩,
      ⟨fun _ ⟨_,p⟩ => (h.trap em p).2, fun x hx => le_by_radii em ?_⟩⟩
    · intro ε
      obtain ⟨i,j,p,_,hj,e⟩ := h.approx ε
      exact lt_of_le_of_lt (diff_mono hj (hx i ⟨j,p⟩)) e
    · intro ε
      obtain ⟨i,j,p,hi,_,e⟩ := h.approx ε
      exact lt_of_le_of_lt (diff_mono (hx j ⟨i,p⟩) hi) e
  · rintro ⟨h,k⟩
    refine ⟨hab, sub, hb, fun ε => ?_⟩
    obtain ⟨l,u,p,hl,hu⟩ := darboux_approx em h k ⟨_,half_pos ε.property⟩
    refine ⟨l,u,p,h.1 _ ⟨_,p⟩,k.1 _ ⟨_,p⟩,?_⟩
    apply (sub_lt_iff _ _ _).mpr
    have r := (sub_lt_iff L (half ε.val) l).mp hl
    have t := (translate_lt _ _ (half ε.val)).mpr r
    rw [plus_assoc, twice_half, plus_comm l] at t
    exact lt_trans hu t

theorem integrable_of_gap (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b)
    (h : Gap f a b) : Integrable f a b := by
  obtain ⟨L,M,hL,hM,_⟩ := darboux_extrema em C hab sub hb
  refine ⟨L,hab,sub,hb,fun ε => ?_⟩
  obtain ⟨l,u,p,t⟩ := h ε
  obtain ⟨hl,w,hu⟩ := darboux_bounds p sub hL hM
  exact ⟨l,u,p,hl,le_trans w hu,t⟩

end

end TratadoAnalisis.Chapter21
