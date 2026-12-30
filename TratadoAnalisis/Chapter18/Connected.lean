import TratadoAnalisis.Chapter18.ClosedInterval

/-! §18.7. Separaciones relativas, convexidad para el orden y conexidad.
La frontera de una presunta separación se obtiene directamente por supremo. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D E A B : Set (El F)} {a b x : El F}

/-- La inclusión de cada parte en el dominio viene dada por su apertura relativa. -/
structure Separation (D A B : Set (El F)) : Prop where
  leftOpen : RelativeOpen D A
  rightOpen : RelativeOpen D B
  left : A.Nonempty
  right : B.Nonempty
  apart : ∀ ⦃x⦄, x ∈ A → x ∈ B → False
  covers : D ⊆ A ∪ B

def Connected (D : Set (El F)) := ¬ ∃ A B, Separation D A B

/-- Formulación literal por igualdades de conjuntos. La lógica clásica se
usa para obtener un elemento de cada parte distinta del vacío. -/
theorem separation_iff (em : ∀ p : Prop, p ∨ ¬p) :
    Separation D A B ↔ A ≠ ∅ ∧ B ≠ ∅ ∧ A ∩ B = ∅ ∧ D = A ∪ B ∧
      RelativeOpen D A ∧ RelativeOpen D B := by
  have ne (S : Set (El F)) : S.Nonempty ↔ S ≠ ∅ := by
    constructor
    · rintro ⟨x, h⟩ e
      rw [e] at h
      exact h
    · intro k
      apply recover_prop em
      exact fun h => k (Set.ext fun x =>
        ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim hx⟩)
  constructor
  · intro s
    refine ⟨(ne A).mp s.left, (ne B).mp s.right, Set.ext fun _ => ?_,
      Set.Subset.antisymm s.covers ?_, s.leftOpen, s.rightOpen⟩
    · exact ⟨fun h => s.apart h.1 h.2, fun h => False.elim h⟩
    · exact fun _ h => Or.elim h (fun t => s.leftOpen.sub t) (fun t => s.rightOpen.sub t)
  · rintro ⟨p, q, k, e, u, v⟩
    refine ⟨u, v, (ne A).mpr p, (ne B).mpr q, ?_, fun _ h => e ▸ h⟩
    intro x hx hy
    have t : x ∈ A ∩ B := ⟨hx, hy⟩
    rw [k] at t
    exact t

theorem Separation.symm (s : Separation D A B) : Separation D B A :=
  ⟨s.rightOpen, s.leftOpen, s.right, s.left, fun _ u v => s.apart v u,
    fun _ h => Or.symm (s.covers h)⟩

theorem Separation.complement (s : Separation D A B) : D \ A = B := by
  refine Set.ext fun _ => ⟨fun h => Or.resolve_left (s.covers h.1) h.2, ?_⟩
  exact fun h => ⟨s.rightOpen.sub h, fun t => s.apart t h⟩

theorem connected_iff_clopen (em : ∀ p : Prop, p ∨ ¬p) :
    Connected D ↔ ∀ A, RelativeOpen D A → RelativeClosed D A → A = ∅ ∨ A = D := by
  constructor
  · intro h A u v
    rcases em A.Nonempty with p | p
    · right
      refine Set.Subset.antisymm u.sub (fun x hx => recover_prop em fun k => ?_)
      refine h ⟨A, D \ A, u, v.2, p, ⟨x, hx, k⟩, fun _ l r => r.2 l, ?_⟩
      intro y hy
      exact (em (y ∈ A)).imp_right fun m => ⟨hy, m⟩
    · exact Or.inl (Set.ext fun y => ⟨fun hy => False.elim (p ⟨y, hy⟩), fun hy => False.elim hy⟩)
  · rintro h ⟨A, B, s⟩
    have hc : RelativeClosed D A := ⟨s.leftOpen.sub, s.complement.symm ▸ s.rightOpen⟩
    rcases h A s.leftOpen hc with e | e
    · obtain ⟨x, hx⟩ := s.left
      rw [e] at hx
      exact hx
    · obtain ⟨x, hx⟩ := s.right
      exact s.apart (e.symm ▸ s.rightOpen.sub hx) hx

theorem connected_empty (F : OrderedFieldData.{u}) : Connected (∅ : Set (El F)) := by
  rintro ⟨_, _, s⟩
  obtain ⟨_, h⟩ := s.left
  exact s.leftOpen.sub h

theorem connected_singleton (a : El F) : Connected {a} := by
  rintro ⟨_, _, s⟩
  obtain ⟨x, hx⟩ := s.left
  obtain ⟨y, hy⟩ := s.right
  have u : x = a := s.leftOpen.sub hx
  have v : y = a := s.rightOpen.sub hy
  subst x y
  exact s.apart hx hy

def Interval (D : Set (El F)) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≤ b → closedSegment a b ⊆ D

theorem interval_empty (F : OrderedFieldData.{u}) : Interval (∅ : Set (El F)) :=
  fun _ h => False.elim h

theorem interval_singleton (a : El F) : Interval {a} := by
  intro x hx y hy _ z hz
  change x = a at hx
  change y = a at hy
  subst x y
  exact le_antisymm hz.2 hz.1

theorem interval_closedSegment (a b : El F) : Interval (closedSegment a b) :=
  fun _ u _ v _ _ h => ⟨le_trans u.1 h.1, le_trans h.2 v.2⟩

theorem interval_line (F : OrderedFieldData.{u}) : Interval (Set.univ : Set (El F)) :=
  fun _ _ _ _ _ _ _ => trivial

theorem interval_segment (a b : El F) : Interval (Chapter15.segment a b) :=
  fun _ u _ v _ _ h => ⟨lt_of_lt_of_le u.1 h.1, lt_of_le_of_lt h.2 v.2⟩

theorem interval_leftHalf (a b : El F) : Interval (leftHalf a b) :=
  fun _ u _ v _ _ h => ⟨le_trans u.1 h.1, lt_of_le_of_lt h.2 v.2⟩

theorem interval_rightHalf (a b : El F) : Interval (rightHalf a b) :=
  fun _ u _ v _ _ h => ⟨lt_of_lt_of_le u.1 h.1, le_trans h.2 v.2⟩

theorem interval_rays (a : El F) :
    Interval (above a) ∧ Interval (below a) ∧ Interval {x | a ≤ x} ∧ Interval {x | x ≤ a} :=
  ⟨fun _ u _ _ _ _ h => lt_of_lt_of_le u h.1, fun _ _ _ v _ _ h => lt_of_le_of_lt h.2 v,
    fun _ u _ _ _ _ h => le_trans u h.1, fun _ _ _ v _ _ h => le_trans h.2 v⟩

theorem neg_one_lt_zero (F : OrderedFieldData.{u}) : (-1 : El F) < 0 := by
  have t := sub_small (0 : El F) (pos_one F)
  change 0 + -1 < (0 : El F) at t
  rwa [zero_plus] at t

theorem interval_iff_strict (em : ∀ p : Prop, p ∨ ¬p) :
    Interval D ↔ ∀ a ∈ D, ∀ b ∈ D, Chapter15.segment a b ⊆ D := by
  constructor
  · exact fun h _ u _ v _ k => h _ u _ v (lt_trans k.1 k.2).le (segment_sub k)
  · intro h a u b v _ x hx
    rcases segment_cases em hx with rfl | rfl | k
    · exact u
    · exact v
    · exact h _ u _ v k

private theorem no_ordered_separation (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (s : Separation D A B) (ha : a ∈ A) (hb : b ∈ B) (h : a ≤ b)
    (sub : closedSegment a b ⊆ D) : False := by
  let S := A ∩ closedSegment a b
  have start : a ∈ S := ⟨ha, le_rfl, h⟩
  obtain ⟨c, upper, least⟩ := exists_sup C start
    (show ∀ x ∈ S, x ≤ b from fun _ hx => hx.2.2)
  have ac := upper a start
  have cb := least b (fun _ hx => hx.2.2)
  rcases s.covers (sub ⟨ac, cb⟩) with u | v
  · have l := lt_of_le_of_ne cb (fun e => s.apart u (e.symm ▸ hb))
    obtain ⟨r, k⟩ := (relative_balls s.leftOpen.sub).mp s.leftOpen c u
    obtain ⟨t, p⟩ := neighbor_inter (open_below b c l) (ball_neighbor c r)
    obtain ⟨d, hd, cd⟩ := ball_right c t
    have db : d < b := (p hd).1
    have ds : d ∈ closedSegment a b := ⟨le_trans ac cd.le, db.le⟩
    exact not_le_of_gt cd (upper d ⟨k ⟨sub ds, (p hd).2⟩, ds⟩)
  · obtain ⟨r, k⟩ := (relative_balls s.rightOpen.sub).mp s.rightOpen c v
    obtain ⟨t, ht, l⟩ := approach_sup em least (sub_small c r.property)
    have tr := lt_of_le_of_lt (upper t ht) (lt_plus c r.property)
    exact s.apart ht.1 (k ⟨sub ht.2, mem_ball.mpr ⟨l, tr⟩⟩)

theorem interval_connected (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (h : Interval D) : Connected D := by
  rintro ⟨A, B, s⟩
  obtain ⟨a, ha⟩ := s.left
  obtain ⟨b, hb⟩ := s.right
  have u := s.leftOpen.sub ha
  have v := s.rightOpen.sub hb
  rcases comparable a b with l | l
  · exact no_ordered_separation em C s ha hb l (h a u b v l)
  · exact no_ordered_separation em C s.symm hb ha l (h b v a u l)

/-- Un punto omitido determina por sí solo los dos abiertos de la separación. -/
theorem gap_separation (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ closedSegment a b)
    (k : x ∉ D) : Separation D (D ∩ below x) (D ∩ above x) := by
  have ne : ∀ y ∈ D, y ≠ x := fun _ hy e => k (e ▸ hy)
  refine ⟨⟨_, open_below x, rfl⟩, ⟨_, open_above x, rfl⟩,
    ⟨a, ha, lt_of_le_of_ne hx.1 (ne a ha)⟩, ⟨b, hb, lt_of_le_of_ne hx.2 (ne b hb).symm⟩,
    fun y u v => lt_irrefl y (lt_trans u.2 v.2), ?_⟩
  intro y hy
  rcases comparable y x with l | l
  · exact Or.inl ⟨hy, lt_of_le_of_ne l (ne y hy)⟩
  · exact Or.inr ⟨hy, lt_of_le_of_ne l (ne y hy).symm⟩

theorem connected_interval (em : ∀ p : Prop, p ∨ ¬p) (h : Connected D) : Interval D :=
  fun _ ha _ hb _ _ hx => recover_prop em fun k => h ⟨_, _, gap_separation ha hb hx k⟩

theorem connected_iff_interval (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) :
    Connected D ↔ Interval D := ⟨connected_interval em, interval_connected em C⟩

theorem disconnected_pair (h : a < b) : ¬ Connected {a, b} := by
  obtain ⟨x, ax, xb⟩ := between_el h
  intro k
  have u : a ∈ ({a, b} : Set (El F)) := Or.inl rfl
  have v : b ∈ ({a, b} : Set (El F)) := Or.inr rfl
  exact k ⟨_, _, gap_separation u v (show x ∈ closedSegment a b from ⟨ax.le, xb.le⟩)
    (fun t => Or.elim t (ne_of_gt ax) (ne_of_lt xb))⟩

theorem disconnected_punctured (x : El F) : ¬ Connected ({x}ᶜ : Set (El F)) := by
  have l := sub_small x (pos_one F)
  have r := lt_plus x (pos_one F)
  intro k
  exact k ⟨_, _, gap_separation (D := {x}ᶜ) (a := x - 1) (b := x + 1) (x := x)
    (ne_of_lt l) (ne_of_gt r) ⟨l.le, r.le⟩
    (fun h => h rfl)⟩

theorem relative_inter_sub (h : RelativeOpen D A) (k : E ⊆ D) : RelativeOpen E (E ∩ A) := by
  obtain ⟨V, v, rfl⟩ := h
  exact ⟨V, v, Set.ext fun _ => ⟨fun u => ⟨u.1, u.2.2⟩, fun u => ⟨u.1, k u.1, u.2⟩⟩⟩

private theorem one_side (s : Separation D A B) (h : Connected E) (k : E ⊆ D)
    (p : (E ∩ A).Nonempty) (q : (E ∩ B).Nonempty) : False := by
  refine h ⟨_, _, relative_inter_sub s.leftOpen k, relative_inter_sub s.rightOpen k,
    p, q, fun _ u v => s.apart u.2 v.2, ?_⟩
  intro x hx
  exact Or.imp (fun u => ⟨hx, u⟩) (fun v => ⟨hx, v⟩) (s.covers (k hx))

private theorem no_union_separation (s : Separation (D ∪ E) A B)
    (h : Connected D) (k : Connected E) (p : x ∈ D ∩ E) (u : x ∈ A) : False := by
  obtain ⟨y, hy⟩ := s.right
  rcases s.rightOpen.sub hy with v | v
  · exact one_side s h (fun _ t => Or.inl t) ⟨x, p.1, u⟩ ⟨y, v, hy⟩
  · exact one_side s k (fun _ t => Or.inr t) ⟨x, p.2, u⟩ ⟨y, v, hy⟩

theorem connected_union (h : Connected D) (k : Connected E) (p : (D ∩ E).Nonempty) :
    Connected (D ∪ E) := by
  rintro ⟨A, B, s⟩
  obtain ⟨x, hx⟩ := p
  rcases s.covers (Or.inl hx.1) with u | u
  · exact no_union_separation s h k hx u
  · exact no_union_separation s.symm h k hx u

theorem interval_union (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (h : Interval D) (k : Interval E) (p : (D ∩ E).Nonempty) : Interval (D ∪ E) :=
  connected_interval em (connected_union (interval_connected em C h) (interval_connected em C k) p)

end

end TratadoAnalisis.Chapter18
