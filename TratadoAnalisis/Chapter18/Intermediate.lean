import TratadoAnalisis.Chapter18.ConnectedImage

/-! §§18.9.1–3. Valor intermedio y cambio de signo. Tanto los argumentos
como sus imágenes pueden estar en cualquiera de los dos órdenes. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D I : Set (El F)} {a b y : El F} {f : RFun D}

/-- Pertenencia al segmento de extremos no ordenados, sin elegir una comparación. -/
def BetweenValues (a b y : El F) := (a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a)

def StrictBetween (a b y : El F) := (a < y ∧ y < b) ∨ (b < y ∧ y < a)

theorem interval_between (h : Interval I) (ha : a ∈ I) (hb : b ∈ I)
    (k : BetweenValues a b y) : y ∈ I := by
  rcases k with u | u
  · exact h a ha b hb (le_trans u.1 u.2) u
  · exact h b hb a ha (le_trans u.1 u.2) u

theorem strict_between_bounds (k : StrictBetween a b y) :
    BetweenValues a b y ∧ y ≠ a ∧ y ≠ b := by
  rcases k with u | u
  · exact ⟨Or.inl ⟨u.1.le, u.2.le⟩, ne_of_gt u.1, ne_of_lt u.2⟩
  · exact ⟨Or.inr ⟨u.1.le, u.2.le⟩, ne_of_lt u.2, ne_of_gt u.1⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

private theorem ordered_intermediate (hf : Cont f) (u v : Point D)
    (k : u.val ≤ v.val) (sub : closedSegment u.val v.val ⊆ D)
    (hy : BetweenValues (f u) (f v) y) :
    ∃ c : Point D, c.val ∈ closedSegment u.val v.val ∧ f c = y := by
  have h := interval_restrict_image em C hf (interval_closedSegment _ _) sub
  have l : f u ∈ imageSet (restrictFun f sub) := ⟨⟨u.val, le_rfl, k⟩, rfl⟩
  have r : f v ∈ imageSet (restrictFun f sub) := ⟨⟨v.val, k, le_rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := interval_between h l r hy
  exact ⟨⟨c.val, sub c.property⟩, c.property, hc⟩

theorem intermediate_value (hf : Cont f) (h : Interval I) (sub : I ⊆ D)
    (u v : Point D) (hu : u.val ∈ I) (hv : v.val ∈ I)
    (hy : BetweenValues (f u) (f v) y) :
    ∃ c : Point D, c.val ∈ I ∧ BetweenValues u.val v.val c.val ∧ f c = y := by
  rcases comparable u.val v.val with k | k
  · have l := h _ hu _ hv k
    obtain ⟨c, hc, e⟩ := ordered_intermediate em C hf u v k (fun _ t => sub (l t)) hy
    exact ⟨c, l hc, Or.inl hc, e⟩
  · have l := h _ hv _ hu k
    obtain ⟨c, hc, e⟩ := ordered_intermediate em C hf v u k (fun _ t => sub (l t)) (Or.symm hy)
    exact ⟨c, l hc, Or.inr hc, e⟩

variable {g : RFun (closedSegment a b)}

theorem intermediate_closed (k : a ≤ b) (hg : Cont g)
    (hy : BetweenValues (g ⟨a, le_rfl, k⟩) (g ⟨b, k, le_rfl⟩) y) :
    ∃ c : Point (closedSegment a b), g c = y := by
  obtain ⟨c, _, _, hc⟩ := intermediate_value em C hg (interval_closedSegment a b)
    (fun _ h => h) ⟨a, le_rfl, k⟩ ⟨b, k, le_rfl⟩ ⟨le_rfl, k⟩ ⟨k, le_rfl⟩ hy
  exact ⟨c, hc⟩

theorem intermediate_strict (k : a < b) (hg : Cont g)
    (hy : StrictBetween (g ⟨a, le_rfl, k.le⟩) (g ⟨b, k.le, le_rfl⟩) y) :
    ∃ c : Point (closedSegment a b), c.val ∈ Chapter15.segment a b ∧ g c = y := by
  obtain ⟨t, u, v⟩ := strict_between_bounds hy
  obtain ⟨c, e⟩ := intermediate_closed em C k.le hg t
  refine ⟨c, ⟨lt_of_le_of_ne c.property.1 (fun h => ?_),
    lt_of_le_of_ne c.property.2 (fun h => ?_)⟩, e⟩
  · exact u (e.symm.trans (congrArg g (Subtype.ext h.symm)))
  · exact v (e.symm.trans (congrArg g (Subtype.ext h)))

theorem zero_of_sign_change (k : a < b) (hg : Cont g)
    (hy : (g ⟨a, le_rfl, k.le⟩ < 0 ∧ 0 < g ⟨b, k.le, le_rfl⟩) ∨
          (g ⟨b, k.le, le_rfl⟩ < 0 ∧ 0 < g ⟨a, le_rfl, k.le⟩)) :
    ∃ c : Point (closedSegment a b), c.val ∈ Chapter15.segment a b ∧ g c = 0 :=
  intermediate_strict em C k hg hy

omit C
omit em in
/-- En dos puntos, la inclusión continua alcanza ambos signos y omite el cero. -/
theorem two_point_inclusion (F : OrderedFieldData.{u}) :
    let D : Set (El F) := {-1, 1}
    Cont (inclusion D) ∧ (-1 : El F) < 0 ∧ (0 : El F) < 1 ∧
      imageSet (inclusion D) = D ∧ (0 : El F) ∉ D := by
  intro D
  have t := neg_one_lt_zero F
  refine ⟨continuous_inclusion _, t, pos_one F, Set.ext fun x => ?_, ?_⟩
  · constructor
    · rintro ⟨p, rfl⟩
      exact p.property
    · exact fun h => ⟨⟨x, h⟩, rfl⟩
  · exact fun h => Or.elim h (ne_of_gt t) (ne_of_lt (pos_one F))

/-- En [-1,1] la función con salto en el origen omite el cero. -/
def signJump (F : OrderedFieldData.{u}) : RFun (closedSegment (-1 : El F) 1) :=
  fun x => piece em (x.val < 0) (-1) 1

theorem jump_image (F : OrderedFieldData.{u}) : imageSet (signJump em F) = {-1, 1} := by
  have p := neg_one_lt_zero F
  have q := pos_one F
  have l := (lt_trans p q).le
  apply Set.ext
  intro x
  constructor
  · rintro ⟨u, rfl⟩
    rcases em (u.val < 0) with t | t
    · exact Or.inl (piece_yes em t _ _)
    · exact Or.inr (piece_no em t _ _)
  · change x = -1 ∨ x = 1 → x ∈ imageSet (signJump em F)
    rintro (rfl | rfl)
    · exact ⟨⟨-1, le_rfl, l⟩, piece_yes em p _ _⟩
    · exact ⟨⟨1, l, le_rfl⟩, piece_no em (not_lt_of_ge q.le) _ _⟩

theorem jump_discontinuous (F : OrderedFieldData.{u}) :
    (0 : El F) ∉ imageSet (signJump em F) ∧
      ¬ ContAt (signJump em F) ⟨0, (neg_one_lt_zero F).le, (pos_one F).le⟩ := by
  have p := neg_one_lt_zero F
  have q := pos_one F
  constructor
  · rw [jump_image]
    exact fun h => Or.elim h (ne_of_gt p) (ne_of_lt q)
  intro h
  have a : signJump em F ⟨0, p.le, q.le⟩ ∈ above 0 := by
    change 0 < piece em ((0 : El F) < 0) (-1 : El F) 1
    rw [piece_no em (lt_irrefl _)]
    exact q
  obtain ⟨W, w, z, k⟩ := contAt_open_iff.mp h _ (open_above _) a
  obtain ⟨r, t⟩ := (relative_balls w.sub).mp w _ z
  obtain ⟨s, u⟩ := neighbor_inter (open_above _ _ p) (ball_neighbor 0 r)
  obtain ⟨x, hx, l⟩ := ball_left 0 s
  have b : -1 < x := (u hx).1
  have d : x ∈ closedSegment (-1) 1 := ⟨b.le, (lt_trans l q).le⟩
  obtain ⟨_, v⟩ := k (t ⟨d, (u hx).2⟩)
  change 0 < piece em (x < 0) (-1 : El F) 1 at v
  rw [piece_yes em l] at v
  exact not_lt_of_ge p.le v

end

end TratadoAnalisis.Chapter18
