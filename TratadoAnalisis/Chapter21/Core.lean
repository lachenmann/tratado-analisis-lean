import TratadoAnalisis.Chapter18.Compactness

/-! §§21.2–4. Cotas en cada celda y sumas de rectángulos. La concatenación
registra todos los cortes. Una celda de anchura cero contribuye cero. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

def Controls (f : RFun D) (a b m M : El F) :=
  ∀ x : Point D, x.val ∈ closedSegment a b → m ≤ f x ∧ f x ≤ M

def BoundedOn (f : RFun D) (a b : El F) := ∃ m M, Controls f a b m M

inductive Bracket (f : RFun D) : El F → El F → El F → El F → Prop
  | cell {a b m M : El F} (hab : a ≤ b) (h : Controls f a b m M) :
      Bracket f a b (m * (b-a)) (M * (b-a))
  | join {a c b l u s t : El F} (h : Bracket f a c l u) (k : Bracket f c b s t) :
      Bracket f a b (l+s) (u+t)

def Gap (f : RFun D) (a b : El F) :=
  ∀ ε : Rad F, ∃ l u, Bracket f a b l u ∧ u-l < ε.val

structure HasIntegral (f : RFun D) (a b L : El F) : Prop where
  order : a ≤ b
  domain : closedSegment a b ⊆ D
  bounded : BoundedOn f a b
  approx : ∀ ε : Rad F, ∃ l u, Bracket f a b l u ∧ l ≤ L ∧ L ≤ u ∧ u-l < ε.val

def Integrable (f : RFun D) (a b : El F) := ∃ L, HasIntegral f a b L

theorem seg_sub (h : a ≤ c) (k : d ≤ b) : closedSegment c d ⊆ closedSegment a b :=
  fun _ t => ⟨le_trans h t.1, le_trans t.2 k⟩

theorem Controls.sub (h : Controls f a b m M) (k : a ≤ c) (q : d ≤ b) :
    Controls f c d m M := fun p hp => h p (seg_sub k q hp)

theorem BoundedOn.sub (h : BoundedOn f a b) (k : a ≤ c) (q : d ≤ b) :
    BoundedOn f c d := by
  obtain ⟨m, M, p⟩ := h
  exact ⟨m, M, p.sub k q⟩

theorem sum_width (m a c b : El F) :
    m * (c-a) + m * (b-c) = m * (b-a) := by
  rw [← times_plus, plus_comm, sub_chain]

theorem add_gap (l u s t : El F) : (u+t)-(l+s) = (u-l)+(t-s) :=
  (minus_sum _ _ _ _).symm

theorem diff_mono (h : a ≤ b) (k : d ≤ c) : a-c ≤ b-d :=
  (minus_le _ _ _ _).mpr (add_le_add_el h k)

theorem Bracket.order (h : Bracket f a b l u) : a ≤ b := by
  induction h with
  | cell hab _ => exact hab
  | join _ _ ih ik => exact le_trans ih ik

/-- Cortar atravesando una celda conserva exactamente las dos sumas si
se mantienen las cotas de la celda madre. -/
theorem Bracket.cut (h : Bracket f a b l u) (hc : c ∈ closedSegment a b) :
    ∃ i j k p, Bracket f a c i j ∧ Bracket f c b k p ∧ l = i+k ∧ u = j+p := by
  induction h with
  | @cell a b m M _ h =>
    exact ⟨_, _, _, _, .cell hc.1 (h.sub le_rfl hc.2), .cell hc.2 (h.sub hc.1 le_rfl),
      (sum_width _ _ _ _).symm, (sum_width _ _ _ _).symm⟩
  | @join a d b l u s t h k ih ik =>
    rcases comparable c d with q | q
    · obtain ⟨i,j,w,p,r,z,rfl,rfl⟩ := ih ⟨hc.1, q⟩
      exact ⟨_, _, _, _, r, z.join k, plus_assoc _ _ _, plus_assoc _ _ _⟩
    · obtain ⟨i,j,w,p,r,z,rfl,rfl⟩ := ik ⟨q, hc.2⟩
      exact ⟨_, _, _, _, h.join r, z, (plus_assoc _ _ _).symm, (plus_assoc _ _ _).symm⟩

/-- Inducción simultánea sobre el refinamiento común. El predicado puede
retener las cuatro sumas originales. -/
theorem overlay (P : El F → El F → El F → El F → El F → El F → Prop)
    (leaf : ∀ {a b l u s t : El F}, a ≤ b → Controls f a b l u → Controls g a b s t →
      P a b (l*(b-a)) (u*(b-a)) (s*(b-a)) (t*(b-a)))
    (glue : ∀ {a c b l u s t i j k p : El F}, a ≤ c → c ≤ b →
      P a c l u s t → P c b i j k p → P a b (l+i) (u+j) (s+k) (t+p))
    (h : Bracket f a b l u) (k : Bracket g a b s t) : P a b l u s t := by
  induction h generalizing s t with
  | @cell a b l u hab h =>
    clear hab
    induction k with
    | cell h' t => exact leaf h' h t
    | @join a c b i j s t p q ip iq =>
      have z := glue p.order q.order (ip (h.sub le_rfl q.order)) (iq (h.sub p.order le_rfl))
      rw [sum_width, sum_width] at z
      exact z
  | @join a c b l u m n h k' ih ik =>
    obtain ⟨i,j,w,p,r,z,rfl,rfl⟩ := k.cut (c := c) ⟨h.order, k'.order⟩
    exact glue h.order k'.order (ih r) (ik z)

theorem Bracket.compare (h : Bracket f a b l u) (k : Bracket g a b s t)
    (sub : closedSegment a b ⊆ D)
    (le : ∀ x : Point D, x.val ∈ closedSegment a b → f x ≤ g x) : l ≤ t := by
  refine overlay (f := f) (g := g)
    (fun a b l _ _ t => closedSegment a b ⊆ D →
      (∀ x : Point D, x.val ∈ closedSegment a b → f x ≤ g x) → l ≤ t) ?_ ?_ h k sub le
  · intro a b l u s t hab x y r d
    have ha : a ∈ closedSegment a b := ⟨le_rfl, hab⟩
    let p : Point D := ⟨a, r ha⟩
    exact mul_le_el (le_trans (x p ha).1 (le_trans (d p ha) (y p ha).2))
      ((sub_nonneg_iff _ _).mpr hab)
  · intro a c b l u s t i j k p ac cb x y r d
    exact add_le_add_el (x (Set.Subset.trans (seg_sub le_rfl cb) r)
      (fun p hp => d p (seg_sub le_rfl cb hp))) (y (Set.Subset.trans (seg_sub ac le_rfl) r)
      (fun p hp => d p (seg_sub ac le_rfl hp)))

theorem Bracket.cross (h : Bracket f a b l u) (k : Bracket f a b s t)
    (sub : closedSegment a b ⊆ D) : l ≤ t := h.compare k sub fun _ _ => le_rfl

theorem Bracket.add (h : Bracket f a b l u) (k : Bracket g a b s t) :
    Bracket (addFun f g) a b (l+s) (u+t) := by
  refine overlay (f := f) (g := g)
    (fun a b l u s t => Bracket (addFun f g) a b (l+s) (u+t)) ?_ ?_ h k
  · intro a b l u s t hab x y
    rw [← plus_times, ← plus_times]
    exact .cell hab fun p hp => ⟨add_le_add_el (x p hp).1 (y p hp).1,
      add_le_add_el (x p hp).2 (y p hp).2⟩
  · intro a c b l u s t i j k p _ _ x y
    rw [plus_four l i, plus_four u j]
    exact x.join y

end

end TratadoAnalisis.Chapter21
