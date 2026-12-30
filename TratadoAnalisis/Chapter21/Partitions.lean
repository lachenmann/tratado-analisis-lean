import TratadoAnalisis.Chapter21.Intervals

/-! §§21.1, 21.6, 21.7 y 21.9. Una partición estricta se genera por celdas
y concatenación en un extremo común. No hay particiones de un punto. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

inductive Partition : El F → El F → Type (u+1)
  | leaf {a b : El F} (h : a < b) : Partition a b
  | join {a c b : El F} (p : Partition a c) (q : Partition c b) : Partition a b

theorem Partition.lt (p : Partition a b) : a < b := by
  induction p with
  | leaf h => exact h
  | join _ _ ip iq => exact lt_trans ip iq

def Partition.sum {a b : El F} (p : Partition a b) (w : El F → El F → El F) : El F :=
  match p with
  | @leaf _ x y _ => w x y
  | join i j => i.sum w + j.sum w

def Partition.All {a b : El F} (p : Partition a b) (w : El F → El F → Prop) : Prop :=
  match p with
  | @leaf _ x y _ => w x y
  | join i j => i.All w ∧ j.All w

def Partition.Some {a b : El F} (p : Partition a b) (w : El F → El F → Prop) : Prop :=
  match p with
  | @leaf _ x y _ => w x y
  | join i j => i.Some w ∨ j.Some w

def Fine (p : Partition a b) (δ : Rad F) := p.All fun x y => y-x < δ.val
def Mesh (p : Partition a b) (m : El F) :=
  (p.All fun x y => y-x ≤ m) ∧ (p.Some fun x y => y-x = m)

theorem Partition.widths (p : Partition a b) :
    (p.All fun x y => 0 < y-x) ∧ p.sum (fun x y => y-x) = b-a := by
  induction p with
  | leaf h => exact ⟨(sub_pos_iff _ _).mpr h,rfl⟩
  | join _ _ ip iq =>
    refine ⟨⟨ip.1,iq.1⟩,?_⟩
    rw [sum,ip.2,iq.2,plus_comm,sub_chain]

theorem Partition.weaken (p : Partition a b) {P Q : El F → El F → Prop}
    (h : p.All P) (k : ∀ x y, P x y → Q x y) : p.All Q := by
  induction p with
  | leaf _ => exact k _ _ h
  | join _ _ ip iq => exact ⟨ip h.1,iq h.2⟩

theorem Partition.pick (p : Partition a b) {P Q : El F → El F → Prop}
    (h : p.All P) (k : p.Some Q) : ∃ x y, P x y ∧ Q x y := by
  induction p with
  | @leaf x y _ => exact ⟨x,y,h,k⟩
  | join _ _ ip iq => exact Or.elim k (ip h.1) (iq h.2)

theorem Partition.mesh (p : Partition a b) : ∃ m, Mesh p m := by
  induction p with
  | @leaf x y _ => exact ⟨y-x,le_rfl,rfl⟩
  | join p q ip iq =>
    obtain ⟨m,hm,im⟩ := ip
    obtain ⟨n,hn,in'⟩ := iq
    rcases comparable m n with t | t
    · exact ⟨n,⟨p.weaken hm (fun _ _ k => le_trans k t),hn⟩,Or.inr in'⟩
    · exact ⟨m,⟨hm,q.weaken hn (fun _ _ k => le_trans k t)⟩,Or.inl im⟩

theorem Mesh.unique {p : Partition a b} (h : Mesh p m) (k : Mesh p n) : m = n := by
  obtain ⟨x,y,t,e⟩ := p.pick k.1 h.2
  obtain ⟨v,w,s,d⟩ := p.pick h.1 k.2
  exact le_antisymm (e ▸ t) (d ▸ s)

theorem Mesh.fine_iff {p : Partition a b} (h : Mesh p m) (δ : Rad F) :
    Fine p δ ↔ m < δ.val := by
  constructor
  · intro k
    obtain ⟨x,y,t,e⟩ := p.pick k h.2
    exact e ▸ t
  · exact fun k => p.weaken h.1 fun _ _ t => lt_of_le_of_lt t k

theorem Partition.telescope (p : Partition a b) (g : El F → El F) :
    p.sum (fun x y => g y - g x) = g b - g a := by
  induction p with
  | leaf _ => rfl
  | join _ _ ip iq => rw [sum,ip,iq,plus_comm,sub_chain]

theorem Partition.integral_sum (p : Partition a b) (I : El F → El F → El F)
    (h : p.All fun x y => HasIntegral f x y (I x y)) : HasIntegral f a b (p.sum I) := by
  induction p with
  | leaf _ => exact h
  | join _ _ ip iq => exact (ip h.1).join (iq h.2)

theorem small_factor (hk : 0 ≤ x) (ε : Rad F) : ∃ r : Rad F, x * r.val < ε.val := by
  let s := dividedRadius ε (enlarged hk)
  exact ⟨halfRadius s,scaled_error (K := enlarged hk) (ε := ε) (lt_plus x (pos_one F)).le
    (half_lt s.property) (half_pos s.property).le⟩

theorem equal_width (hr : 0 < r) (a : El F) (n : Nat) :
    ∃ p : Partition a (a + num F (n+1)*r), p.All fun x y => y-x = r := by
  have step (x : El F) : (x+r)-x = r := by
    apply plus_cancel (z := x)
    rw [minus_plus,plus_comm]
  induction n with
  | zero =>
    rw [num_one,one_times]
    exact ⟨.leaf (lt_plus a hr),step a⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    rw [num_add F (n+1) 1,num_one,plus_times,one_times,← plus_assoc]
    exact ⟨p.join (.leaf (lt_plus _ hr)), h,step _⟩

theorem fine_partition (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a < b) (δ : Rad F) :
    ∃ p : Partition a b, Fine p δ ∧ ∃ r, 0 < r ∧ p.All (fun x y => y-x = r) := by
  have w := (sub_pos_iff _ _).mpr hab
  obtain ⟨s,hs⟩ := small_factor w.le δ
  obtain ⟨n,hn⟩ := cofinal_radii em C s
  let r := (b-a)*radius F n
  have hr : 0 < r := mul_pos_el w (radius_pos F n)
  have fin : r < δ.val := lt_of_le_of_lt (mul_left (hn n le_rfl).2.le w.le) hs
  have eq : a + num F (n+1)*r = b := by
    unfold r radius
    rw [times_comm (num F _),div_cancel,plus_comm,minus_plus]
  have hp := equal_width hr a n
  rw [eq] at hp
  obtain ⟨p,hp⟩ := hp
  exact ⟨p,p.weaken hp (fun _ _ he => he.symm ▸ fin),r,hr,hp⟩

end

end TratadoAnalisis.Chapter21
