import TratadoAnalisis.Chapter18.Connected

/-! §18.8. Una separación de la imagen induce una separación del dominio
por preimágenes, incluso para las restricciones con dominio vacío. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D I A B : Set (El F)} {f : RFun D}

theorem relative_preimage (hf : Cont f) (u : RelativeOpen (imageSet f) A) :
    RelativeOpen D (effective f A) := by
  obtain ⟨V, v, rfl⟩ := u
  have e : effective f (imageSet f ∩ V) = effective f V := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨hx, _, k⟩
      exact ⟨hx, k⟩
    · rintro ⟨hx, k⟩
      exact ⟨hx, ⟨⟨x, hx⟩, rfl⟩, k⟩
  rw [e]
  exact cont_open_iff.mp hf V v

private theorem preimage_nonempty (sub : A ⊆ imageSet f) (u : A.Nonempty) :
    (effective f A).Nonempty := by
  obtain ⟨y, hy⟩ := u
  obtain ⟨p, rfl⟩ := sub hy
  exact ⟨p.val, p.property, hy⟩

theorem Separation.preimage (s : Separation (imageSet f) A B) (hf : Cont f) :
    Separation D (effective f A) (effective f B) := by
  refine ⟨relative_preimage hf s.leftOpen, relative_preimage hf s.rightOpen,
    preimage_nonempty s.leftOpen.sub s.left, preimage_nonempty s.rightOpen.sub s.right, ?_, ?_⟩
  · rintro x ⟨hx, a⟩ ⟨_, b⟩
    exact s.apart a b
  · intro x hx
    rcases s.covers (show f ⟨x, hx⟩ ∈ imageSet f from ⟨_, rfl⟩) with a | b
    · exact Or.inl ⟨hx, a⟩
    · exact Or.inr ⟨hx, b⟩

theorem connected_image (hf : Cont f) (h : Connected D) : Connected (imageSet f) := by
  rintro ⟨A, B, s⟩
  exact h ⟨_, _, s.preimage hf⟩

theorem connected_restrict_image (hf : Cont f) (h : Connected I) (sub : I ⊆ D) :
    Connected (imageSet (restrictFun f sub)) :=
  connected_image (hf.restrict sub) h

theorem interval_image (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hf : Cont f)
    (h : Interval D) : Interval (imageSet f) :=
  connected_interval em (connected_image hf (interval_connected em C h))

theorem interval_restrict_image (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (hf : Cont f)
    (h : Interval I) (sub : I ⊆ D) : Interval (imageSet (restrictFun f sub)) :=
  interval_image em C (hf.restrict sub) h

/-- La preimagen de un singleton por el cuadrado puede ser disconexa. -/
theorem square_preimage (em : ∀ p : Prop, p ∨ ¬p)
    (h : (-1 : El F) ∈ D) (k : (1 : El F) ∈ D) :
    effective (restrictFun (squareFun F) (Set.subset_univ D)) {1} = {-1, 1} := by
  apply Set.ext
  intro x
  change (∃ _ : x ∈ D, x*x = 1) ↔ x = -1 ∨ x = 1
  constructor
  · rintro ⟨_, e⟩
    rcases em (x + 1 = 0) with a | a
    · exact Or.inl (neg_eq a)
    · have z : (x - 1) * (x + 1) = 0 * (x + 1) := by
        rw [← diff_squares, times_one, e, zero_times]
        exact plus_neg _
      have t := minus_plus x 1
      rw [times_cancel a z, zero_plus] at t
      exact Or.inr t.symm
  · rintro (rfl | rfl)
    · exact ⟨h, by rw [neg_times, times_neg, neg_neg_el, times_one]⟩
    · exact ⟨k, times_one _⟩

theorem disconnected_preimage (em : ∀ p : Prop, p ∨ ¬p) (F : OrderedFieldData.{u}) :
    let D := closedSegment (-(1+1) : El F) (1+1)
    let p := restrictFun (squareFun F) (Set.subset_univ D)
    Interval D ∧ Cont p ∧ Connected ({1} : Set (El F)) ∧ ¬ Connected (effective p {1}) := by
  intro D p
  have lt := lt_trans (neg_one_lt_zero F) (pos_one F)
  have r := (lt_plus (1 : El F) (pos_one F)).le
  have l : (-(1+1) : El F) ≤ -1 := by
    apply (translate _ _ (1+1 : El F)).mp
    rw [plus_comm (-(1+1) : El F), plus_neg, ← plus_assoc, plus_comm (-1 : El F), plus_neg,
      zero_plus]
    exact (pos_one F).le
  have h : (-1 : El F) ∈ D := ⟨l, le_trans lt.le r⟩
  have k : (1 : El F) ∈ D := ⟨le_trans l lt.le, r⟩
  refine ⟨interval_closedSegment _ _, (continuous_square F).restrict (Set.subset_univ D),
    connected_singleton _, ?_⟩
  dsimp only [p]
  rw [square_preimage em h k]
  exact disconnected_pair lt

end

end TratadoAnalisis.Chapter18
