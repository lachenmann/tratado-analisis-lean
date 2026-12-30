import TratadoAnalisis.Chapter21.Mesh

/-! §21.9. Etiquetas fijadas por inducción finita. El control por malla se exige
para todos los puntos de cada celda, sin elegir una familia infinita. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

inductive Tagged (f : RFun D) : {a b : El F} → Partition a b → El F → Prop
  | leaf {a b : El F} (h : a < b) (x : Point D) (hx : x.val ∈ closedSegment a b) :
      Tagged f (.leaf h) (f x * (b-a))
  | join {a c b s t : El F} {p : Partition a c} {q : Partition c b}
      (h : Tagged f p s) (k : Tagged f q t) : Tagged f (p.join q) (s+t)

def TagLimit (f : RFun D) (a b J : El F) :=
  ∀ ε : Rad F, ∃ δ : Rad F, ∀ (p : Partition a b) (s : El F),
    Fine p δ → Tagged f p s → s ∈ ball J ε

variable {p : Partition a b}

theorem tagged_exists (f : RFun D) (p : Partition a b) (sub : closedSegment a b ⊆ D) :
    ∃ s, Tagged f p s := by
  induction p with
  | @leaf a b h =>
    have k : a ∈ closedSegment a b := ⟨le_rfl,h.le⟩
    exact ⟨_,.leaf h ⟨a,sub k⟩ k⟩
  | join p q ip iq =>
    obtain ⟨_,x⟩ := ip (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)
    obtain ⟨_,y⟩ := iq (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub)
    exact ⟨_,x.join y⟩

theorem Tagged.trap (k : Tagged f p s) (h : Darboux f p l u) : l ≤ s ∧ s ≤ u := by
  induction k generalizing l u with
  | leaf t x hx =>
    cases h with
    | leaf _ q =>
      have nn := (sub_nonneg_iff _ _).mpr t.le
      exact ⟨mul_le_el (q.bounds x hx).1 nn,mul_le_el (q.bounds x hx).2 nn⟩
  | join _ _ ip iq =>
    cases h with
    | join q r =>
      exact ⟨add_le_add_el (ip q).1 (iq r).1,add_le_add_el (ip q).2 (iq r).2⟩

theorem LocalExtrema.near (h : LocalExtrema f a b m M) (em : ∀ p : Prop, p ∨ ¬p)
    (ε : Rad F) :
    (∃ x : Point D, x.val ∈ closedSegment a b ∧ f x - m < ε.val) ∧
    ∃ y : Point D, y.val ∈ closedSegment a b ∧ M - f y < ε.val := by
  constructor
  · apply recover_prop em
    intro bad
    apply not_lt_of_ge (h.inf (m+ε.val) ?_) (lt_plus m ε.property)
    intro x hx
    apply le_of_no_lt em
    intro k
    rw [plus_comm] at k
    exact bad ⟨x,hx,(sub_lt_iff _ _ _).mpr k⟩
  · apply recover_prop em
    intro bad
    apply not_lt_of_ge (h.sup (M-ε.val) ?_) (sub_small M ε.property)
    intro y hy
    apply le_of_no_lt em
    intro k
    have z := (sub_lt_iff _ _ _).mp k
    rw [plus_comm] at z
    exact bad ⟨y,hy,(sub_lt_iff _ _ _).mpr z⟩

theorem Darboux.tag_approx (h : Darboux f p l u) (em : ∀ p : Prop, p ∨ ¬p)
    (ε : Rad F) : ∃ s t, Tagged f p s ∧ Tagged f p t ∧ s-l < ε.val ∧ u-t < ε.val := by
  induction h generalizing ε with
  | @leaf a b m M hab h =>
    have w := (sub_pos_iff _ _).mpr hab
    obtain ⟨r,k⟩ := small_factor w.le ε
    obtain ⟨⟨x,hx,e⟩,y,hy,d⟩ := h.near em r
    refine ⟨_,_,.leaf hab x hx,.leaf hab y hy,?_,?_⟩
    · have z := (scale_lt _ _ w).mpr e
      rw [times_comm (f x - m),times_minus,times_comm _ (f x),times_comm _ m,times_comm r.val (b-a)] at z
      exact lt_trans z k
    · have z := (scale_lt _ _ w).mpr d
      rw [times_comm (M - f y),times_minus,times_comm _ M,times_comm _ (f y),times_comm r.val (b-a)] at z
      exact lt_trans z k
  | join _ _ ih ik =>
    obtain ⟨_,_,p,q,h,k⟩ := ih (halfRadius ε)
    obtain ⟨_,_,p',q',h',k'⟩ := ik (halfRadius ε)
    refine ⟨_,_,p.join p',q.join q',?_,?_⟩
    · rw [add_gap]; exact sum_small (ε := ε) h h'
    · rw [add_gap]; exact sum_small (ε := ε) k k'

theorem HasIntegral.tag_limit (h : HasIntegral f a b L)
    (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a < b) : TagLimit f a b L := by
  intro ε
  obtain ⟨δ,k⟩ := h.fine_gap em C hab ε
  refine ⟨δ,fun p s fin hs => ?_⟩
  obtain ⟨l,u,P⟩ := darboux_exists em C p h.domain h.bounded
  have v := k p l u fin P
  exact lt_of_le_of_lt (cell_distance (hs.trap P) (h.trap em P.bracket)) v

theorem TagLimit.unique (h : TagLimit f a b L) (k : TagLimit f a b M)
    (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a < b)
    (sub : closedSegment a b ⊆ D) : L = M := by
  have close (ε : Rad F) : mag (L-M) < ε.val := by
    obtain ⟨δ,v⟩ := h (halfRadius ε)
    obtain ⟨η,w⟩ := k (halfRadius ε)
    have ex : ∃ p : Partition a b, Fine p δ ∧ Fine p η := by
      rcases comparable δ.val η.val with t | t
      · obtain ⟨p,q,_⟩ := fine_partition em C hab δ
        exact ⟨p,q,p.weaken q fun _ _ z => lt_of_lt_of_le z t⟩
      · obtain ⟨p,q,_⟩ := fine_partition em C hab η
        exact ⟨p,p.weaken q (fun _ _ z => lt_of_lt_of_le z t),q⟩
    obtain ⟨p,pδ,pη⟩ := ex
    obtain ⟨s,t⟩ := tagged_exists f p sub
    have y : mag (L-s) < half ε.val := by rw [dist_symm]; exact v p s pδ t
    have z := error_add y (show mag (s-M) < half ε.val from w p s pη t)
    rwa [sub_chain] at z
  apply le_antisymm
  · exact le_by_radii em fun ε => lt_of_le_of_lt (sides _).2 (close ε)
  · apply le_by_radii em
    intro ε
    refine lt_of_le_of_lt (sides _).2 ?_
    rw [dist_symm]
    exact close ε

theorem tagged_iff (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hab : a < b)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b) :
    TagLimit f a b L ↔ HasIntegral f a b L := by
  refine ⟨fun h => ?_,fun h => h.tag_limit em C hab⟩
  have gap : Gap f a b := by
    intro ε
    let r := halfRadius (halfRadius ε)
    obtain ⟨δ,w⟩ := h r
    obtain ⟨p,fin,_⟩ := fine_partition em C hab δ
    obtain ⟨l,u,P⟩ := darboux_exists em C p sub hb
    obtain ⟨s,t,hs,ht,k,d⟩ := P.tag_approx em r
    have v : L-s < r.val := lt_of_le_of_lt (sides _).2
      (by rw [dist_symm]; exact w p s fin hs)
    have z : t-L < r.val := lt_of_le_of_lt (sides _).2 (w p t fin ht)
    have e := sum_small (ε := ε) (sum_small (ε := halfRadius ε) d z)
      (sum_small (ε := halfRadius ε) v k)
    rw [sub_chain,sub_chain,sub_chain] at e
    exact ⟨_,_,P.bracket,e⟩
  obtain ⟨M,k⟩ := integrable_of_gap em C hab.le sub hb gap
  exact (h.unique (k.tag_limit em C hab) em C hab sub).symm ▸ k

end

end TratadoAnalisis.Chapter21
