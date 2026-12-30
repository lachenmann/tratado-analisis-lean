import TratadoAnalisis.Chapter22.Accumulation

/-! §22.2. Oscilación y derivada relativa de la acumulada en un punto de continuidad. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

theorem translate_error {r : El F} :
    mag (x-y) ≤ r ↔ -r+y ≤ x ∧ x ≤ r+y := by
  rw [mag_le,← translate (-r) (x-y) y,← translate (x-y) r y,minus_plus]

theorem ball_between {r : Rad F} (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    closedSegment x y ⊆ ball c r := by
  rw [ball_segment] at hx hy ⊢
  exact fun _ t => ⟨lt_of_lt_of_le hx.1 t.1,lt_of_le_of_lt t.2 hy.2⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {f : RFun (closedSegment a b)} (h : Integrable f a b)
variable {p : Point (closedSegment a b)}

theorem accum_oscillation (z : Point (puncture p)) {r : El F}
    (osc : ∀ t : Point (closedSegment a b), t.val ∈ closedSegment p.val z.val ∨
      t.val ∈ closedSegment z.val p.val → mag (f t - f p) ≤ r) :
    mag (slope (accum em C h) p z - f p) ≤ r := by
  let q : Point (closedSegment a b) := ⟨_,z.property.1⟩
  apply translate_error.mpr
  have t := slope_spec (accum em C h) p z
  rcases split_lt em p.val q.val with k|k
  · exact accum_mean em C h k (fun u hu => translate_error.mp (osc u (Or.inl hu))) t
  · have ne : q.val ≠ p.val := z.property.2
    apply accum_mean em C h (lt_of_le_of_ne k ne)
      (fun u hu => translate_error.mp (osc u (Or.inr hu)))
    rw [← opp_diff,neg_times,t,opp_diff]

theorem accum_deriv (ha : p.val ∈ derived (closedSegment a b)) (hc : ContAt f p) :
    Deriv (accum em C h) p (f p) := by
  refine deriv_iff.mpr ⟨ha,fun ε => ?_⟩
  obtain ⟨δ,t⟩ := hc (halfRadius ε)
  refine ⟨δ,fun z hz => lt_of_le_of_lt (accum_oscillation em C h z ?_) (half_lt ε.property)⟩
  intro u hu
  have v : u.val ∈ ball p.val δ :=
    hu.elim (fun k => ball_between (center _ _) hz k) (fun k => ball_between hz (center _ _) k)
  exact le_of_lt (t u v)

include em in
theorem interval_acc (hab : a < b) (q : Point (closedSegment a b)) :
    q.val ∈ derived (closedSegment a b) := by
  apply derived_mono segment_sub
  rw [derived_segment em hab]
  exact q.property

theorem accum_primitive (hc : Cont f) : Primitive f (accum em C h) := by
  exact ⟨Set.Subset.rfl,(accum_uniform em C h).cont,fun p hp =>
    accum_deriv em C h (segment_acc hp) (hc p)⟩

theorem continuous_primitive (hab : a ≤ b) (hc : Cont f) :
    ∃ h : Integrable f a b, Primitive f (accum em C h) ∧ accum em C h (lo hab) = 0 := by
  have k := integrable_cont em C hab Set.Subset.rfl hc
  exact ⟨k,accum_primitive em C k hc,(accum_endpoints em C k hab).1⟩

end

end TratadoAnalisis.Chapter22
