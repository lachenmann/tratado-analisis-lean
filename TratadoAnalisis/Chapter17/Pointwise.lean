import TratadoAnalisis.Chapter17.Core

/-! §§17.1 y 17.6. Radios reales, puntos aislados y límites perforados. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable {f : RFun D} {p : Point D}

theorem continuous_at_iff :
    ContAt f p ↔ ∀ ε : El F, 0 < ε → ∃ δ : El F, 0 < δ ∧
      ∀ x : Point D, mag (x.val-p.val) < δ → mag (f x-f p) < ε := by
  constructor
  · intro h ε e
    obtain ⟨δ, t⟩ := h ⟨ε, e⟩
    exact ⟨δ.val, δ.property, t⟩
  · intro h ε
    obtain ⟨δ, d, t⟩ := h ε.val ε.property
    exact ⟨⟨δ, d⟩, t⟩

theorem uniform_iff :
    Uniform f ↔ ∀ ε : El F, 0 < ε → ∃ δ : El F, 0 < δ ∧
      ∀ x y : Point D, mag (x.val-y.val) < δ → mag (f x-f y) < ε := by
  constructor
  · intro h ε e
    obtain ⟨δ, t⟩ := h ⟨ε, e⟩
    exact ⟨δ.val, δ.property, t⟩
  · intro h ε
    obtain ⟨δ, d, t⟩ := h ε.val ε.property
    exact ⟨⟨δ, d⟩, t⟩

theorem uniform_empty (f : RFun (∅ : Set (El F))) : Uniform f :=
  fun _ => ⟨unitRad F, fun x => False.elim x.property⟩

theorem continuous_isolated (h : Isolated D p.val) : ContAt f p := by
  obtain ⟨r, hr⟩ := h.2
  intro ε
  refine ⟨r, fun x hx => ?_⟩
  have t : x.val ∈ ball p.val r ∩ D := ⟨hx, x.property⟩
  rw [hr] at t
  have e : x = p := Subtype.ext t
  rw [e]
  exact center _ _

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem continuous_of_not_acc (ha : p.val ∉ derived D) : ContAt f p :=
  continuous_isolated ((isolated_iff em).mpr ⟨p.property, ha⟩)

theorem continuous_iff_limit (ha : p.val ∈ derived D) :
    ContAt f p ↔ HasLimit f p.val (f p) :=
  ⟨fun h => h.limit ha, fun h => full_of_center h em (Or.inr ⟨p.property, rfl⟩)⟩

theorem continuous_cases :
    ContAt f p ↔ Isolated D p.val ∨ HasLimit f p.val (f p) := by
  constructor
  · intro h
    rcases em (p.val ∈ derived D) with k | k
    · exact Or.inr (h.limit k)
    · exact Or.inl ((isolated_iff em).mpr ⟨p.property, k⟩)
  · rintro (h | h)
    · exact continuous_isolated h
    · exact (continuous_iff_limit em h.1).mpr h

/-- Ejemplo de §17.1.4. Un cambio en el origen conserva el límite y rompe la continuidad. -/
theorem discontinuous_spike (F : OrderedFieldData.{u}) :
    HasLimit (changedZero em F) 0 0 ∧ ¬ ContAt (changedZero em F) ⟨0, trivial⟩ := by
  refine ⟨changed_limit em F, fun h => ?_⟩
  have e := (h.limit (whole_acc _)).unique em (changed_limit em F)
  rw [changed_value] at e
  exact ne_of_gt (pos_one F) e

/-- La mitad del radio proporciona un infractor sin seleccionar sucesiones. -/
theorem spike_witness (r : Rad F) :
    half r.val ∈ ball 0 r ∧
    mag (changedZero em F ⟨half r.val, trivial⟩ - changedZero em F ⟨0, trivial⟩) = 1 := by
  have p := half_pos r.property
  constructor
  · change mag (half r.val - 0) < r.val
    rw [minus_zero, mag_of_nonneg p.le]
    exact half_lt r.property
  · rw [changed_value]
    have e : changedZero em F ⟨half r.val, trivial⟩ = 0 :=
      piece_no em (ne_of_gt p) _ _
    rw [e, dist_symm, minus_zero, mag_one]

theorem continuous_pair (f : RFun ({x, y} : Set (El F))) : Cont f := by
  intro p
  apply continuous_of_not_acc em
  change p.val ∉ derived ({x} ∪ {y} : Set (El F))
  rw [derived_union em, derived_single em, derived_single em]
  exact fun t => t.elim (fun h => h) (fun h => h)

end

end TratadoAnalisis.Chapter17
