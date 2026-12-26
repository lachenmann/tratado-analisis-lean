import TratadoAnalisis.Chapter17.Bounds
import TratadoAnalisis.Chapter17.Counterexamples

/-! §17.6.7. Los dos ejemplos distinguen continuidad puntual y uniforme. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

theorem continuous_square (F : OrderedFieldData.{u}) : Cont (squareFun F) :=
  (continuous_inclusion _).mul (continuous_inclusion _)

theorem square_lipschitz (h : ∀ t ∈ D, mag t ≤ M) (p q : Point D) :
    mag (p.val * p.val - q.val * q.val) ≤ (M+M) * mag (p.val-q.val) := by
  rw [diff_squares, mag_mul, times_comm (mag (p.val-q.val))]
  exact mul_le_el (le_trans (mag_add _ _) (add_le_add_el (h _ p.property) (h _ q.property)))
    (mag_pos _)

theorem uniform_square_restrict (h : BoundedDomain D) :
    Uniform (restrictFun (squareFun F) (Set.subset_univ D)) := by
  obtain ⟨K, p, k⟩ := bounded_inclusion_iff.mp h
  apply uniform_of_lipschitz (le_trans p (add_bound K p))
  exact square_lipschitz (D := D) (fun t ht => k ⟨t, ht⟩)

theorem continuous_unitRecip (F : OrderedFieldData.{u}) : Cont (unitRecip F) := by
  have k : unitDomain F ⊆ nonzeroDomain (inclusion (unitDomain F)) :=
    fun _ h => ⟨h, ne_of_gt (show 0 < _ from h.1)⟩
  exact (continuous_inclusion (unitDomain F)).reciprocal.restrict k

theorem line_unbounded (F : OrderedFieldData.{u}) :
    ¬ BoundedFun (inclusion (Set.univ : Set (El F))) := by
  intro h
  exact square_not_uniform F ((uniform_inclusion _).mul (uniform_inclusion _) h h)

theorem unit_not_separated (F : OrderedFieldData.{u}) :
    ¬ Separated (inclusion (unitDomain F)) := by
  intro s
  have k : unitDomain F ⊆ nonzeroDomain (inclusion (unitDomain F)) :=
    fun _ h => ⟨h, ne_of_gt (show 0 < _ from h.1)⟩
  exact unitRecip_not_uniform F (((uniform_inclusion _).reciprocal s).restrict k)

theorem inverse_not_uniform (F : OrderedFieldData.{u}) :
    ¬ Uniform (reciprocalFun (inclusion (Set.univ : Set (El F)))) := by
  intro h
  have k : unitDomain F ⊆ nonzeroDomain (inclusion Set.univ) :=
    fun _ t => ⟨trivial, ne_of_gt (show 0 < _ from t.1)⟩
  exact unitRecip_not_uniform F (h.restrict k)

theorem nonuniform_examples (F : OrderedFieldData.{u}) :
    (Cont (squareFun F) ∧ ¬ Uniform (squareFun F) ∧
      ∀ D : Set (El F), BoundedDomain D →
        Uniform (restrictFun (squareFun F) (Set.subset_univ D))) ∧
    (Cont (unitRecip F) ∧ ¬ Uniform (unitRecip F)) :=
  ⟨⟨continuous_square F, square_not_uniform F, fun _ => uniform_square_restrict⟩,
    continuous_unitRecip F, unitRecip_not_uniform F⟩

end

end TratadoAnalisis.Chapter17
