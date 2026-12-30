import TratadoAnalisis.Chapter21.Variation

/-! §§21.1 y 21.2.7. El dato de la partición es el par de su longitud y el
triple de nodos. La parentización del recorrido finito no altera el par. -/

namespace TratadoAnalisis.Chapter21

universe u
open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge Naturals.OrderedArithmetic
open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.RelationalFunctions

noncomputable section
variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a b c x y : El F}
variable {n : Nat} {l r : List (El F)}

theorem ordinal_index {i : ZFSet.{u}} (h : i ∈ natEncode n) :
    ∃ k : Nat, k < n ∧ i = natEncode k := by
  induction n with
  | zero => exact (ZFSet.notMem_empty _ h).elim
  | succ m ih =>
    rcases ZFSet.mem_insert_iff.mp h with e|t
    · exact ⟨m,Nat.lt_succ_self m,e⟩
    · obtain ⟨k,hk,e⟩ := ih t
      exact ⟨k,Nat.lt_succ_of_lt hk,e⟩

def listTriple (D : Set (El F)) (n : Nat) (l : List (El F)) :=
  functionOfRelation (natEncode n) (encode D)
    (fun i v => ∃ k : Nat, ∃ h : k < l.length, i = natEncode k ∧ v = l[k].val)

theorem listTriple_mem (len : l.length = n) (sub : ∀ x ∈ l, x ∈ D) :
    listTriple D n l ∈ functionSpace (natEncode n) (encode D) := by
  apply functionOfRelation_mem
  intro i hi
  obtain ⟨k,hk,rfl⟩ := ordinal_index hi
  have h : k < l.length := len.symm ▸ hk
  refine ⟨l[k].val,⟨mem_encode.mpr (sub _ (List.getElem_mem h)),k,h,rfl,rfl⟩,?_⟩
  rintro _ ⟨_,j,hj,e,rfl⟩
  have eq := natEncode_injective e
  subst j
  rfl

theorem listTriple_at (len : l.length = n) (sub : ∀ x ∈ l, x ∈ D)
    (k : Nat) (h : k < l.length) :
    FunctionValue (natEncode n) (encode D) (listTriple D n l) (natEncode k) l[k].val :=
  functionOfRelation_value_iff.mpr
    ⟨(natEncode_mem_natEncode_iff k n).mpr (len ▸ h),
     mem_encode.mpr (sub _ (List.getElem_mem h)),k,h,rfl,rfl⟩

theorem listTriple_inj (hl : l.length = n) (hr : r.length = n)
    (sl : ∀ x ∈ l, x ∈ D) (sr : ∀ x ∈ r, x ∈ D)
    (e : listTriple D n l = listTriple D n r) : l = r := by
  apply List.ext_getElem (hl.trans hr.symm)
  intro k hk h
  have t := listTriple_at hl sl k hk
  rw [e] at t
  exact El.ext (functionValue_unique (listTriple_mem hr sr)
    ((natEncode_mem_natEncode_iff k n).mpr (hl ▸ hk)) t (listTriple_at hr sr k h))

theorem Partition.nodes_sub (p : Partition a b) : ∀ z ∈ p.nodes, z ∈ closedSegment a b :=
  fun _ t => p.node_mem (p.nodes_mem.mp t)

def Partition.nodeTriple (p : Partition a b) :=
  listTriple (closedSegment a b) (p.cells+1) p.nodes

def Partition.code (p : Partition a b) := ZFSet.pair (natEncode p.cells) p.nodeTriple

theorem Partition.typed (p : Partition a b) :
    IsFunctionTriple (natEncode (p.cells+1)) (encode (closedSegment a b)) p.nodeTriple :=
  TA_PRO_00014_mem_functionSpace_iff.mp (listTriple_mem p.nodes_length p.nodes_sub)

theorem Partition.code_eq_iff (p q : Partition a b) :
    p.code = q.code ↔ ∀ z, p.Node z ↔ q.Node z := by
  have eq : p.nodes = q.nodes → p.cells = q.cells := fun h =>
    Nat.succ.inj (p.nodes_length.symm.trans ((congrArg List.length h).trans q.nodes_length))
  unfold code nodeTriple
  rw [ZFSet.pair_inj]
  constructor
  · rintro ⟨e,t⟩
    have k := natEncode_injective e
    rw [k] at t
    have s := listTriple_inj (p.nodes_length.trans (congrArg Nat.succ k)) q.nodes_length
      p.nodes_sub q.nodes_sub t
    intro z
    rw [← p.nodes_mem,← q.nodes_mem,s]
  · intro h
    have s := p.nodes_unique q h
    rw [eq s,s]
    exact ⟨rfl,rfl⟩

theorem partition_of_nodes (l : List (El F)) (h : (a :: (l ++ [b])).Pairwise (· < ·)) :
    ∃ p : Partition a b, p.nodes = a :: (l ++ [b]) := by
  induction l generalizing a with
  | nil => exact ⟨.leaf ((List.pairwise_cons.mp h).1 b List.mem_cons_self),rfl⟩
  | cons z l ih =>
    obtain ⟨hz,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨p,hp⟩ := ih ht
    exact ⟨.join (.leaf (hz z List.mem_cons_self)) p,congrArg (List.cons a) hp⟩

theorem Partition.nodes_form (p : Partition a b) :
    ∃ l : List (El F), p.nodes = a :: (l ++ [b]) := by
  suffices ∃ l : List (El F), p.tail = l ++ [b] by
    obtain ⟨l,h⟩ := this
    exact ⟨l,congrArg (List.cons a) h⟩
  induction p with
  | leaf _ => exact ⟨[],rfl⟩
  | join p q _ ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨p.tail ++ l, by rw [tail,h,List.append_assoc]⟩

def partitionAmbient (I : ZFSet.{u}) :=
  pairAmbient omegaTA (pairAmbient omegaTA (pairAmbient ({I} : ZFSet.{u})
    (ZFSet.powerset (cartesianProductFoundational omegaTA I))))

def partitionSet (a b : El F) :=
  ZFSet.sep (fun z => ∃ p : Partition a b, z = p.code)
    (partitionAmbient (encode (closedSegment a b)))

theorem Partition.code_mem (p : Partition a b) : p.code ∈ partitionSet a b := by
  refine ZFSet.mem_sep.mpr ⟨?_,p,rfl⟩
  obtain ⟨G,hG,t⟩ := TA_PRO_00014_mem_functionSpace_iff.mp
    (listTriple_mem p.nodes_length p.nodes_sub)
  unfold code nodeTriple
  rw [hG]
  refine pair_mem_pairAmbient (natEncode_mem_omegaTA _)
    (pair_mem_pairAmbient (natEncode_mem_omegaTA _)
      (pair_mem_pairAmbient (ZFSet.mem_singleton.mpr rfl) (ZFSet.mem_powerset.mpr ?_)))
  intro z hz
  obtain ⟨i,hi,v,hv,rfl⟩ := t.1 z hz
  obtain ⟨k,_,rfl⟩ := ordinal_index hi
  exact mem_cartesianProductFoundational.mpr ⟨natEncode_mem_omegaTA k,hv⟩

theorem partitions_iff : (∃ z, z ∈ partitionSet a b) ↔ a < b := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨p,_⟩ := (ZFSet.mem_sep.mp h).2
    exact p.lt
  · exact fun h => ⟨_,(Partition.leaf h).code_mem⟩

theorem Partition.cover (p : Partition a b) (hx : x ∈ closedSegment a b) :
    p.Some (fun s t => x ∈ closedSegment s t) := by
  induction p with
  | leaf _ => exact hx
  | @join a c b _ _ ih ik =>
    rcases comparable x c with h|h
    · exact Or.inl (ih ⟨hx.1,h⟩)
    · exact Or.inr (ik ⟨h,hx.2⟩)

def Cell (p : Partition a b) (x y : El F) := p.Some (fun s t => x = s ∧ y = t)

theorem Cell.bounds {p : Partition a b} (h : Cell p x y) : a ≤ x ∧ x < y ∧ y ≤ b := by
  induction p with
  | leaf hl =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨le_rfl,hl,le_rfl⟩
  | join p q ih ik =>
    rcases h with h|h
    · obtain ⟨u,v,w⟩ := ih h
      exact ⟨u,v,le_trans w q.lt.le⟩
    · obtain ⟨u,v,w⟩ := ik h
      exact ⟨le_trans p.lt.le u,v,w⟩

theorem Cell.interior_unique {p : Partition a b} {z w : El F}
    (h : Cell p x y) (k : Cell p z w) (u : c ∈ Chapter15.segment x y)
    (v : c ∈ Chapter15.segment z w) : x = z ∧ y = w := by
  induction p with
  | leaf _ => exact ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩
  | join p q ih ik =>
    rcases h with h|h <;> rcases k with k|k
    · exact ih h k
    · exact ((not_lt_of_ge (le_trans (Cell.bounds (p := p) h).2.2
        (Cell.bounds (p := q) k).1)) (lt_trans v.1 u.2)).elim
    · exact ((not_lt_of_ge (le_trans (Cell.bounds (p := p) k).2.2
        (Cell.bounds (p := q) h).1)) (lt_trans u.1 v.2)).elim
    · exact ik h k

theorem partitionSet_iff {z : ZFSet.{u}} :
    z ∈ partitionSet a b ↔ ∃ l : List (El F),
      (a :: (l ++ [b])).Pairwise (· < ·) ∧
      z = ZFSet.pair (natEncode (l.length+1))
        (listTriple (closedSegment a b) (l.length+2) (a :: (l ++ [b]))) := by
  have length : ∀ (p : Partition a b) (s : List (El F)), p.nodes = a :: (s ++ [b]) →
      p.cells = s.length + 1 := by
    intro p s hs
    have t := p.nodes_length
    rw [hs,List.length_cons,List.length_append,List.length_singleton] at t
    exact (Nat.succ.inj t).symm
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := (ZFSet.mem_sep.mp h).2
    obtain ⟨s,hs⟩ := p.nodes_form
    refine ⟨s,hs ▸ p.nodes_strict,?_⟩
    unfold Partition.code Partition.nodeTriple
    rw [length p s hs,hs]
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨p,hp⟩ := partition_of_nodes s hs
    have t := p.code_mem
    unfold Partition.code Partition.nodeTriple at t
    rwa [length p s hp,hp] at t

/-! §21.9.1. La lista recorre las hojas de izquierda a derecha. Se retiene
cada etiqueta incluso cuando distintas elecciones producen la misma suma. -/

inductive Labelled (f : RFun D) : {a b : El F} → Partition a b → List (El F) → El F → Prop
  | leaf {a b : El F} (h : a < b) (x : Point D) (hx : x.val ∈ closedSegment a b) :
      Labelled f (.leaf h) [x.val] (f x * (b-a))
  | join {a c b s t : El F} {p : Partition a c} {q : Partition c b} {l r : List (El F)}
      (h : Labelled f p l s) (k : Labelled f q r t) : Labelled f (p.join q) (l++r) (s+t)

variable {f : RFun D} {p : Partition a b} {s t : El F}

theorem tagged_iff_labelled : Tagged f p s ↔ ∃ l, Labelled f p l s := by
  constructor
  · intro h
    induction h with
    | leaf h x hx => exact ⟨_,.leaf h x hx⟩
    | join _ _ ih ik =>
      obtain ⟨_,u⟩ := ih
      obtain ⟨_,v⟩ := ik
      exact ⟨_,.join u v⟩
  · rintro ⟨l,h⟩
    induction h with
    | leaf h x hx => exact .leaf h x hx
    | join _ _ ih ik => exact .join ih ik

theorem Labelled.length (h : Labelled f p l s) : l.length = p.cells := by
  induction h with
  | leaf _ _ _ => rfl
  | join _ _ ih ik => rw [List.length_append,ih,ik,Partition.cells_join]

theorem Labelled.sub (h : Labelled f p l s) : ∀ z ∈ l, z ∈ closedSegment a b := by
  induction h with
  | leaf _ _ hx =>
    intro z hz
    exact (List.mem_singleton.mp hz).symm ▸ hx
  | @join a c b s t p q l r _ _ ih ik =>
    intro z hz
    rcases List.mem_append.mp hz with u|u
    · exact seg_sub le_rfl q.lt.le (ih z u)
    · exact seg_sub p.lt.le le_rfl (ik z u)

theorem Labelled.change {E : Set (El F)} (h : Labelled f p l s)
    (g : RFun E) (sub : closedSegment a b ⊆ E) : ∃ t, Labelled g p l t := by
  induction h with
  | leaf h x hx => exact ⟨_,.leaf h ⟨_,sub hx⟩ hx⟩
  | @join a c b s t p q l r _ _ ih ik =>
    obtain ⟨_,u⟩ := ih (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)
    obtain ⟨_,v⟩ := ik (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub)
    exact ⟨_,.join u v⟩

def tagSet (p : Partition a b) :=
  let I := closedSegment a b
  ZFSet.sep (fun τ => ∃ l s, Labelled (inclusion I) p l s ∧
    τ = listTriple I p.cells l) (functionSpace (natEncode p.cells) (encode I))

def TaggedValue (f : RFun D) (p : Partition a b) (τ : ZFSet.{u}) (s : El F) :=
  ∃ l, Labelled f p l s ∧ τ = listTriple (closedSegment a b) p.cells l

theorem TaggedValue.mem {τ : ZFSet.{u}} (h : TaggedValue f p τ s) : τ ∈ tagSet p := by
  obtain ⟨l,k,rfl⟩ := h
  obtain ⟨v,hv⟩ := k.change (inclusion (closedSegment a b)) Set.Subset.rfl
  unfold tagSet
  dsimp only
  rw [ZFSet.mem_sep]
  exact ⟨listTriple_mem k.length k.sub,l,v,hv,rfl⟩

theorem tagged_graph : Tagged f p s ↔ ∃ τ ∈ tagSet p, TaggedValue f p τ s := by
  constructor
  · intro h
    obtain ⟨l,k⟩ := tagged_iff_labelled.mp h
    have w : TaggedValue f p _ s := ⟨l,k,rfl⟩
    exact ⟨_,w.mem,w⟩
  · rintro ⟨_,_,l,k,_⟩
    exact tagged_iff_labelled.mpr ⟨l,k⟩

theorem tagSet_nonempty (p : Partition a b) : ∃ τ, τ ∈ tagSet p := by
  obtain ⟨_,h⟩ := tagged_exists (inclusion (closedSegment a b)) p Set.Subset.rfl
  obtain ⟨τ,t,_⟩ := tagged_graph.mp h
  exact ⟨τ,t⟩

theorem Labelled.unique (h : Labelled f p l s) (k : Labelled f p r t) (e : l = r) :
    s = t := by
  induction h generalizing r t with
  | leaf h x hx =>
    cases k with
    | leaf _ y _ =>
      have eq : x = y := Subtype.ext (List.cons.inj e).1
      rw [eq]
  | join h₁ h₂ ih ik =>
    cases k with
    | join k₁ k₂ =>
      obtain ⟨e₁,e₂⟩ := List.append_inj e (h₁.length.trans k₁.length.symm)
      rw [ih k₁ e₁,ik k₂ e₂]

theorem TaggedValue.unique {τ : ZFSet.{u}} (h : TaggedValue f p τ s)
    (k : TaggedValue f p τ t) : s = t := by
  obtain ⟨l,u,e⟩ := h
  obtain ⟨r,v,d⟩ := k
  exact u.unique v (listTriple_inj u.length v.length u.sub v.sub (e.symm.trans d))

theorem tag_value (f : RFun D) (sub : closedSegment a b ⊆ D)
    {τ : ZFSet.{u}} (h : τ ∈ tagSet p) : ∃! s, TaggedValue f p τ s := by
  unfold tagSet at h
  dsimp only at h
  rw [ZFSet.mem_sep] at h
  obtain ⟨_,l,v,k,e⟩ := h
  obtain ⟨s,u⟩ := k.change f sub
  have w : TaggedValue f p τ s := ⟨l,u,e⟩
  exact ⟨s,w,fun _ t => t.unique w⟩

end
end TratadoAnalisis.Chapter21
