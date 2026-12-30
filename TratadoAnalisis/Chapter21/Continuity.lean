import TratadoAnalisis.Chapter21.Exact

/-! §21.7. Una cota de oscilación en cada celda da una cota para la brecha. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

theorem LocalExtrema.oscillation (h : LocalExtrema f a b m M)
    (k : ∀ x y : Point D, x.val ∈ closedSegment a b → y.val ∈ closedSegment a b →
      f x - f y ≤ r) : M-m ≤ r := by
  apply (sub_le_iff _ _ _).mpr
  rw [plus_comm]
  apply (sub_le_iff _ _ _).mp
  apply h.inf
  intro y hy
  apply (sub_le_iff _ _ _).mpr
  rw [plus_comm]
  exact h.sup _ fun x hx => (sub_le_iff _ _ _).mp (k x y hx hy)

theorem cell_distance (hx : x ∈ closedSegment a b) (hy : y ∈ closedSegment a b) :
    mag (x-y) ≤ b-a := by
  apply (mag_le _ _).mpr
  rw [opp_diff]
  exact ⟨diff_mono hx.1 hy.2,diff_mono hx.2 hy.1⟩

theorem Darboux.oscillation {p : Partition a b} {δ : Rad F} (h : Darboux f p l u)
    (fin : Fine p δ)
    (k : ∀ x y : Point D, x.val ∈ closedSegment a b → y.val ∈ closedSegment a b →
      x.val ∈ ball y.val δ → f x - f y ≤ r) : u-l ≤ r*(b-a) := by
  induction h with
  | @leaf a b m M hab h =>
    have osc := h.oscillation (r := r)
      (fun x y hx hy => k x y hx hy (lt_of_le_of_lt (cell_distance hx hy) fin))
    have t := mul_le_el osc ((sub_nonneg_iff _ _).mpr hab.le)
    rw [times_comm (M-m),times_minus,times_comm _ M,times_comm _ m] at t
    exact t
  | join h q ih iq =>
    have z := add_le_add_el
      (ih fin.1 (fun x y hx hy => k x y (seg_sub le_rfl q.bracket.order hx)
        (seg_sub le_rfl q.bracket.order hy)))
      (iq fin.2 (fun x y hx hy => k x y (seg_sub h.bracket.order le_rfl hx)
        (seg_sub h.bracket.order le_rfl hy)))
    rw [sum_width] at z
    rw [add_gap]
    exact z

theorem uniform_gap (hab : a ≤ b) (sub : closedSegment a b ⊆ D)
    (hf : Uniform (restrictFun f sub)) (ε : Rad F) :
    ∃ δ : Rad F, ∀ (p : Partition a b) (l u : El F), Fine p δ → Darboux f p l u → u-l < ε.val := by
  obtain ⟨η,hη⟩ := small_factor ((sub_nonneg_iff _ _).mpr hab) ε
  rw [times_comm] at hη
  obtain ⟨δ,hδ⟩ := hf η
  refine ⟨δ,fun p l u fin h => lt_of_le_of_lt (h.oscillation fin ?_) hη⟩
  exact fun x y hx hy t => le_trans (sides _).2
    (show mag (f x - f y) < η.val from hδ ⟨_,hx⟩ ⟨_,hy⟩ t).le

theorem integrable_uniform (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hb : BoundedOn f a b)
    (hf : Uniform (restrictFun f sub)) : Integrable f a b := by
  rcases em (a = b) with e | e
  · subst b
    exact ⟨_,integral_singleton f (sub ⟨le_rfl,le_rfl⟩)⟩
  apply integrable_of_gap em C hab sub hb
  intro ε
  obtain ⟨δ,hδ⟩ := uniform_gap hab sub hf ε
  obtain ⟨p,fin,_⟩ := fine_partition em C (lt_of_le_of_ne hab e) δ
  obtain ⟨l,u,q⟩ := darboux_exists em C p sub hb
  exact ⟨l,u,q.bracket,hδ p l u fin q⟩

theorem integrable_cont (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (hf : Cont f) : Integrable f a b := by
  have k := hf.restrict sub
  obtain ⟨p,q,t⟩ := weierstrass_segment em C hab k
  exact integrable_uniform em C hab sub
    ⟨_,_,fun x hx => t ⟨x.val,hx⟩⟩ (uniform_closedSegment em C k)

theorem integrable_polynomial (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {i : Nat} (c : Coeffs F i) (hab : a ≤ b) :
    Integrable (restrictFun (polynomial c) (Set.subset_univ (closedSegment a b))) a b :=
  integrable_cont em C hab (Set.Subset.refl _) ((continuous_polynomial c).restrict _)

theorem integrable_rational (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    {i j : Nat} (c : Coeffs F i) (d : Coeffs F j) (hab : a ≤ b)
    (sub : closedSegment a b ⊆ nonzeroDomain (polynomial d)) :
    Integrable (restrictFun (rationalFun c d) sub) a b :=
  integrable_cont em C hab (Set.Subset.refl _) ((continuous_rational c d).restrict sub)

end

end TratadoAnalisis.Chapter21
