import TratadoAnalisis.Chapter21.Refinement

/-! §§21.2.6–9 y 21.6.2. Efecto de un corte en las sumas óptimas y monotonía bajo refinamiento. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

variable {p : Partition a b} {q : Partition a c} {w : Partition c b}

theorem Cut.exact (h : Cut p q w) (hc : p.Node c)
    (P : Darboux f p l u) (Q : Darboux f q m n) (W : Darboux f w s t) :
    l = m+s ∧ u = n+t := by
  induction h generalizing l u m n s t with
  | leaf _ ac cb => exact (Or.elim hc (ne_of_gt ac) (ne_of_lt cb)).elim
  | middle _ _ => exact P.unique (Q.join W)
  | @left a c d b p q w h z ih =>
    cases P with
    | join p' z' =>
      cases W with
      | join w' z'' =>
        have hp : p.Node c := Or.elim hc id
          (fun k => (not_lt_of_ge (z.node_mem k).1 w.lt).elim)
        obtain ⟨rfl,rfl⟩ := ih hp p' Q w'
        obtain ⟨rfl,rfl⟩ := z'.unique z''
        exact ⟨plus_assoc _ _ _,plus_assoc _ _ _⟩
  | @right a d c b z p q w h ih =>
    cases P with
    | join z' p' =>
      cases Q with
      | join z'' q' =>
        have hp : p.Node c := Or.elim hc
          (fun k => (not_lt_of_ge (z.node_mem k).2 q.lt).elim) id
        obtain ⟨rfl,rfl⟩ := ih hp p' q' W
        obtain ⟨rfl,rfl⟩ := z'.unique z''
        exact ⟨(plus_assoc _ _ _).symm,(plus_assoc _ _ _).symm⟩

theorem Darboux.refine (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b)
    {r : Partition a b} (h : Darboux f p l u) (k : Darboux f r s t)
    (z : Refines r p) : l ≤ s ∧ t ≤ u := by
  induction h generalizing s t with
  | leaf _ v => exact k.global v.bounds
  | @join a c b l u m n i j p' q' ih ik =>
    obtain ⟨x,y,d⟩ := r.cut em i.lt j.lt
    have sx := Set.Subset.trans (seg_sub (a := a) le_rfl j.lt.le) sub
    have sy := Set.Subset.trans (seg_sub i.lt.le (b := b) le_rfl) sub
    have hx := hb.sub le_rfl j.lt.le
    have hy := hb.sub i.lt.le le_rfl
    obtain ⟨_,_,X⟩ := darboux_exists em C x sx hx
    obtain ⟨_,_,Y⟩ := darboux_exists em C y sy hy
    obtain ⟨e,g⟩ := d.exact (z c (Or.inl i.ends.2)) k X Y
    obtain ⟨rx,ry⟩ := d.inherited z
    obtain ⟨hl,hu⟩ := ih sx hx X rx
    obtain ⟨hm,hn⟩ := ik sy hy Y ry
    rw [e,g]
    exact ⟨add_le_add_el hl hm,add_le_add_el hu hn⟩

theorem Darboux.nonnegative (h : Darboux f p l u) (sub : closedSegment a b ⊆ D) : 0 ≤ u-l :=
  (sub_nonneg_iff _ _).mpr (h.bracket.cross h.bracket sub)

theorem Darboux.gap_bound (h : Darboux f p l u) (k : Controls f a b m M) :
    u-l ≤ (M-m)*(b-a) := by
  obtain ⟨x,y⟩ := h.global k
  rw [times_comm (M-m),times_minus,times_comm _ M,times_comm _ m]
  exact diff_mono y x

/-- Un corte nuevo afecta a una sola celda. La pérdida no supera
la oscilación global por la anchura máxima permitida. -/
theorem Cut.gap (h : Cut p q w) (P : Darboux f p l u) (Q : Darboux f q x y)
    (W : Darboux f w s t) (sub : closedSegment a b ⊆ D)
    (hf : Controls f a b m M) (fin : p.All (fun a b => b-a ≤ r)) (hr : 0 ≤ r) :
    u-l ≤ (y-x + (t-s)) + (M-m)*r := by
  have h0 : 0 ≤ M-m := by
    have ha : a ∈ closedSegment a b := ⟨le_rfl,p.lt.le⟩
    have z := hf ⟨a,sub ha⟩ ha
    exact (sub_nonneg_iff _ _).mpr (le_trans z.1 z.2)
  induction h generalizing l u x y s t with
  | leaf _ ac cb =>
    have nn := (Q.join W).nonnegative sub
    rw [add_gap] at nn
    refine le_trans (le_trans (P.gap_bound hf) (mul_left fin h0)) ?_
    rw [plus_comm (_ + _) _]
    exact add_bound _ nn
  | middle _ _ =>
    obtain ⟨e,d⟩ := P.unique (Q.join W)
    rw [e,d,add_gap]
    exact add_bound _ (product_nn h0 hr)
  | @left a c d b p q w h z ih =>
    cases P with
    | join p' z' =>
      cases W with
      | join w' z'' =>
        obtain ⟨rfl,rfl⟩ := z'.unique z''
        have v := ih p' Q w' (Set.Subset.trans (seg_sub le_rfl z.lt.le) sub)
          (hf.sub le_rfl z.lt.le) fin.1
        rw [add_gap,add_gap _ _ _ _,← plus_assoc,plus_swap _ (_ - _) ((M-m)*r)]
        exact add_le_add_el v le_rfl
  | @right a d c b z p q w h ih =>
    cases P with
    | join z' p' =>
      cases Q with
      | join z'' q' =>
        obtain ⟨rfl,rfl⟩ := z'.unique z''
        have v := ih p' q' W (Set.Subset.trans (seg_sub z.lt.le le_rfl) sub)
          (hf.sub z.lt.le le_rfl) fin.2
        rw [add_gap,add_gap _ _ _ _,plus_assoc (_ - _) (_ - _) (_ - _),plus_assoc]
        exact add_le_add_el le_rfl v

end

end TratadoAnalisis.Chapter21
