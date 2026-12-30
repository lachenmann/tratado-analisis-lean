import TratadoAnalisis.Chapter21.ExactAlgebra

/-! §21.2.7. Identificación de las particiones con sus listas estrictas de nodos. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def Partition.tail {a b : El F} (p : Partition a b) : List (El F) :=
  match p with
  | @leaf _ _ y _ => [y]
  | join i j => i.tail ++ j.tail

def Partition.nodes (p : Partition a b) := a :: p.tail

theorem Partition.tail_bounds (p : Partition a b) (h : x ∈ p.tail) : a < x ∧ x ≤ b := by
  induction p with
  | leaf h' =>
    rw [tail,List.mem_singleton] at h
    rw [h]
    exact ⟨h',le_rfl⟩
  | join p q ih ik =>
    rcases List.mem_append.mp h with t | t
    · exact ⟨(ih t).1,le_trans (ih t).2 q.lt.le⟩
    · exact ⟨lt_trans p.lt (ik t).1,(ik t).2⟩

theorem Partition.tail_last (p : Partition a b) : b ∈ p.tail := by
  induction p with
  | leaf _ => exact List.mem_cons_self
  | join _ _ _ ik => exact List.mem_append.mpr (Or.inr ik)

theorem Partition.nodes_mem (p : Partition a b) : x ∈ p.nodes ↔ p.Node x := by
  induction p with
  | leaf _ =>
    simp [nodes,tail,Node]
  | @join a c b p q ih ik =>
    have h : x = c → x ∈ p.tail := fun e => e.symm ▸ p.tail_last
    simp only [nodes,tail,List.mem_cons,List.mem_append,Node] at ih ik ⊢
    rw [← ih,← ik]
    constructor
    · rintro (e|e|e)
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr e)
      · exact Or.inr (Or.inr e)
    · rintro ((e|e)|(e|e))
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inl (h e))
      · exact Or.inr (Or.inr e)

theorem Partition.nodes_strict (p : Partition a b) : p.nodes.Pairwise (· < ·) := by
  have t (x y : El F) (q : Partition x y) :
      q.nodes.Pairwise (· < ·) ↔ q.tail.Pairwise (· < ·) :=
    ⟨fun h => (List.pairwise_cons.mp h).2,
      fun k => List.pairwise_cons.mpr ⟨fun _ h => (q.tail_bounds h).1,k⟩⟩
  rw [t]
  induction p with
  | leaf _ => exact List.pairwise_singleton _ _
  | join p q ip iq =>
    exact List.pairwise_append.mpr ⟨ip,iq,fun _ h _ k =>
      lt_of_le_of_lt (p.tail_bounds h).2 (q.tail_bounds k).1⟩

theorem Partition.nodes_length (p : Partition a b) : p.nodes.length = p.cells+1 := by
  suffices h : p.tail.length = p.cells by rw [nodes,List.length_cons,h]
  induction p with
  | leaf _ => rfl
  | join _ _ ih ik => rw [tail,List.length_append,ih,ik,cells_join]

theorem strict_list_unique {l r : List (El F)} (hl : l.Pairwise (· < ·))
    (hr : r.Pairwise (· < ·)) (e : ∀ x, x ∈ l ↔ x ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons x _ => exact (List.not_mem_nil ((e x).mpr List.mem_cons_self)).elim
  | cons x l ih =>
    cases r with
    | nil => exact (List.not_mem_nil ((e x).mp List.mem_cons_self)).elim
    | cons y r =>
      obtain ⟨p,q⟩ := List.pairwise_cons.mp hl
      obtain ⟨s,t⟩ := List.pairwise_cons.mp hr
      have xy : x = y := by
        rcases List.mem_cons.mp ((e x).mp List.mem_cons_self) with h | h
        · exact h
        rcases List.mem_cons.mp ((e y).mpr List.mem_cons_self) with k | k
        · exact k.symm
        exact (not_lt_of_ge (s _ h).le (p _ k)).elim
      subst y
      refine congrArg (List.cons x) (ih q t ?_)
      intro z
      constructor
      · intro hz
        exact (List.mem_cons.mp ((e z).mp (List.mem_cons_of_mem _ hz))).resolve_left
          (ne_of_gt (p _ hz))
      · intro hz
        exact (List.mem_cons.mp ((e z).mpr (List.mem_cons_of_mem _ hz))).resolve_left
          (ne_of_gt (s _ hz))

theorem Partition.nodes_unique (p q : Partition a b) (e : ∀ x, p.Node x ↔ q.Node x) :
    p.nodes = q.nodes :=
  strict_list_unique p.nodes_strict q.nodes_strict fun x =>
    p.nodes_mem.trans ((e x).trans q.nodes_mem.symm)

end

end TratadoAnalisis.Chapter21
