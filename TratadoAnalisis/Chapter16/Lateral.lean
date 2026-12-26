import TratadoAnalisis.Chapter16.Core

/-! §§16.5.1–6. Restricciones laterales y reconstrucción del límite
sobre los lados del dominio que acumulan en el punto. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a x L M : El F} {f : RFun D}

def leftDomain (D : Set (El F)) (a : El F) := D ∩ below a
def rightDomain (D : Set (El F)) (a : El F) := D ∩ above a

theorem left_sub (D : Set (El F)) (a : El F) : leftDomain D a ⊆ D := fun _ t => t.1
theorem right_sub (D : Set (El F)) (a : El F) : rightDomain D a ⊆ D := fun _ t => t.1

theorem sides_union (D : Set (El F)) (a : El F) :
    D \ {a} = leftDomain D a ∪ rightDomain D a := by
  apply Set.ext
  intro x
  constructor
  · intro h
    have t : x ≠ a := h.2
    rcases comparable x a with k | k
    · exact Or.inl ⟨h.1, lt_of_le_of_ne k t⟩
    · exact Or.inr ⟨h.1, lt_of_le_of_ne k t.symm⟩
  · rintro (h | h)
    · exact ⟨h.1, ne_of_lt (show x < a from h.2)⟩
    · exact ⟨h.1, ne_of_gt (show a < x from h.2)⟩

theorem sides_disjoint (D : Set (El F)) (a : El F) :
    leftDomain D a ∩ rightDomain D a = ∅ :=
  empty_by fun x h => lt_asymm (show x < a from h.1.2) h.2.2

theorem sides_exclude (D : Set (El F)) (a : El F) : a ∉ leftDomain D a ∪ rightDomain D a := by
  rw [← sides_union]
  exact fun h => h.2 rfl

theorem accumulation_sides (em : ∀ p : Prop, p ∨ ¬p) (D : Set (El F)) (a : El F) :
    a ∈ derived D ↔ a ∈ derived (leftDomain D a) ∨ a ∈ derived (rightDomain D a) := by
  constructor
  · intro h
    change a ∈ derived (leftDomain D a) ∪ derived (rightDomain D a)
    rw [← derived_union em, ← sides_union]
    apply acc_iff.mpr
    intro r
    obtain ⟨x, hx, k, b⟩ := acc_iff.mp h r
    exact ⟨x, ⟨hx, k⟩, k, b⟩
  · rintro (h | h)
    · exact derived_mono (left_sub D a) h
    · exact derived_mono (right_sub D a) h

theorem right_acc_example (a : El F) :
    let D := {x : El F | a ≤ x}
    leftDomain D a = ∅ ∧ a ∈ derived (rightDomain D a) := by
  intro D
  refine ⟨empty_by (fun x h => not_lt_of_ge (show a ≤ x from h.1) h.2), acc_iff.mpr ?_⟩
  intro r
  obtain ⟨x, b, k⟩ := ball_right a r
  exact ⟨x, ⟨k.le, k⟩, ne_of_gt k, b⟩

def LeftLimit (f : RFun D) (a L : El F) := HasLimit (restrictFun f (left_sub D a)) a L
def RightLimit (f : RFun D) (a L : El F) := HasLimit (restrictFun f (right_sub D a)) a L

theorem left_distance (k : x < a) : mag (x - a) = a - x :=
  (dist_symm x a).trans (mag_of_nonneg ((sub_pos_iff a x).mpr k).le)

theorem right_distance (k : a < x) : mag (x - a) = x - a :=
  mag_of_nonneg ((sub_pos_iff x a).mpr k).le

theorem left_iff (ha : a ∈ derived (leftDomain D a)) :
    LeftLimit f a L ↔ ∀ ε : Rad F, ∃ δ : Rad F, ∀ x : Point D,
      0 < a - x.val → a - x.val < δ.val → mag (f x - L) < ε.val := by
  constructor
  · intro h ε
    obtain ⟨δ, t⟩ := h.2 ε
    refine ⟨δ, fun x p k => ?_⟩
    have l := (sub_pos_iff _ _).mp p
    rw [← left_distance l] at k
    exact t ⟨_, x.property, l⟩ (ne_of_lt l) k
  · intro h
    refine ⟨ha, fun ε => ?_⟩
    obtain ⟨δ, t⟩ := h ε
    refine ⟨δ, fun x _ k => ?_⟩
    have l : x.val < a := x.property.2
    exact t ⟨_, x.property.1⟩ ((sub_pos_iff _ _).mpr l) (by rw [← left_distance l]; exact k)

theorem right_iff (ha : a ∈ derived (rightDomain D a)) :
    RightLimit f a L ↔ ∀ ε : Rad F, ∃ δ : Rad F, ∀ x : Point D,
      0 < x.val - a → x.val - a < δ.val → mag (f x - L) < ε.val := by
  constructor
  · intro h ε
    obtain ⟨δ, t⟩ := h.2 ε
    refine ⟨δ, fun x p k => ?_⟩
    have l := (sub_pos_iff _ _).mp p
    rw [← right_distance l] at k
    exact t ⟨_, x.property, l⟩ (ne_of_gt l) k
  · intro h
    refine ⟨ha, fun ε => ?_⟩
    obtain ⟨δ, t⟩ := h ε
    refine ⟨δ, fun x _ k => ?_⟩
    have l : a < x.val := x.property.2
    exact t ⟨_, x.property.1⟩ ((sub_pos_iff _ _).mpr l) (by rw [← right_distance l]; exact k)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem LeftLimit.unique (h : LeftLimit f a L) (k : LeftLimit f a M) : L = M :=
  HasLimit.unique em h k

theorem RightLimit.unique (h : RightLimit f a L) (k : RightLimit f a M) : L = M :=
  HasLimit.unique em h k

/-- Un lado inactivo admite un radio sin argumentos perforados. Este
lema sólo aporta una estimación local, sin atribuir un límite al lado. -/
theorem near_of_active {P : Point D → Prop} (h : a ∈ derived D → Near D a P) :
    Near D a P := by
  rcases em (a ∈ derived D) with k | k
  · exact h k
  have t : a ∈ (closure (D \ {a}))ᶜ := k
  rw [compl_closure em] at t
  obtain ⟨r, b⟩ := t
  exact ⟨r, fun x ne p => (b p ⟨x.property, ne⟩).elim⟩

theorem active_sides (ha : a ∈ derived D) : HasLimit f a L ↔
    (a ∈ derived (leftDomain D a) → LeftLimit f a L) ∧
    (a ∈ derived (rightDomain D a) → RightLimit f a L) := by
  constructor
  · exact fun h => ⟨h.restrict (left_sub D a), h.restrict (right_sub D a)⟩
  · rintro ⟨l, r⟩
    refine ⟨ha, fun ε => ?_⟩
    obtain ⟨u, hu⟩ := near_of_active em (D := leftDomain D a) (a := a)
      (P := fun x => restrictFun f (left_sub D a) x ∈ ball L ε) (fun k => (l k).2 ε)
    obtain ⟨v, hv⟩ := near_of_active em (D := rightDomain D a) (a := a)
      (P := fun x => restrictFun f (right_sub D a) x ∈ ball L ε) (fun k => (r k).2 ε)
    obtain ⟨δ, hδ⟩ := neighbor_inter (ball_neighbor a u) (ball_neighbor a v)
    refine ⟨δ, fun x ne b => ?_⟩
    have t : x.val ∈ D \ {a} := ⟨x.property, ne⟩
    rw [sides_union] at t
    rcases t with p | p
    · exact hu ⟨_, p⟩ ne (hδ b).1
    · exact hv ⟨_, p⟩ ne (hδ b).2

theorem both_sides (l : a ∈ derived (leftDomain D a)) (r : a ∈ derived (rightDomain D a)) :
    HasLimit f a L ↔ LeftLimit f a L ∧ RightLimit f a L := by
  rw [active_sides em ((accumulation_sides em D a).mpr (Or.inl l))]
  exact ⟨fun h => ⟨h.1 l, h.2 r⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

theorem left_only (l : a ∈ derived (leftDomain D a)) (r : a ∉ derived (rightDomain D a)) :
    HasLimit f a L ↔ LeftLimit f a L := by
  rw [active_sides em ((accumulation_sides em D a).mpr (Or.inl l))]
  exact ⟨fun h => h.1 l, fun h => ⟨fun _ => h, fun k => (r k).elim⟩⟩

theorem right_only (l : a ∉ derived (leftDomain D a)) (r : a ∈ derived (rightDomain D a)) :
    HasLimit f a L ↔ RightLimit f a L := by
  rw [active_sides em ((accumulation_sides em D a).mpr (Or.inr r))]
  exact ⟨fun h => h.2 r, fun h => ⟨fun k => (l k).elim, fun _ => h⟩⟩

end

end TratadoAnalisis.Chapter16
