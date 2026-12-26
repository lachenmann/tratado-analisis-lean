import TratadoAnalisis.Chapter15.RationalLine
import TratadoAnalisis.Chapter15.Uncountable

/-! §15.9.9. Copia racional y complemento denso por traslación de un real omitido. -/

namespace TratadoAnalisis.Chapter15

universe u

open Chapter12 Chapter13 Chapter14

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {x y z : El F}

def translateQ (z : El F) : Set (El F) := {x | ∃ q : Q.{u}, j F q + z = x}

theorem translate_enumeration (z : El F) :
    Enumerates (fun n => rationalList F n + z) (translateQ z) := by
  intro x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, t⟩ := (rational_enumeration F _).mp ⟨q, rfl⟩
    exact ⟨n, congrArg (fun v => v + z) t⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨q, t⟩ := enumerated_mem (rational_enumeration F) n
    exact ⟨q, congrArg (fun v => v + z) t⟩

theorem translate_irrational (k : z ∉ rationalLine F) : translateQ z ⊆ (rationalLine F)ᶜ := by
  rintro _ ⟨q, rfl⟩ ⟨p, t⟩
  apply k
  refine ⟨p - q, ?_⟩
  change j F (p + -q) = z
  rw [j_add, j_neg, t, plus_comm (j F q), plus_assoc, plus_neg, plus_zero]

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem exists_irrational : ∃ z, z ∉ rationalLine F := by
  obtain ⟨z, k⟩ := missing_real em C (rationalList F)
  refine ⟨z, fun h => ?_⟩
  obtain ⟨n, t⟩ := (rational_enumeration F z).mp h
  exact k n t

theorem dense_translate (z : El F) : DenseSet (translateQ z) := by
  apply dense_intervals.mpr
  intro x y h
  have t : x - z < y - z := (translate_lt _ _ (-z)).mpr h
  obtain ⟨q, l, r⟩ := complete_dense em C _ _ t
  have a := (translate_lt _ _ z).mpr l
  have b := (translate_lt _ _ z).mpr r
  rw [minus_plus] at a b
  exact ⟨_, ⟨a, b⟩, q, rfl⟩

theorem dense_irrationals : DenseSet (rationalLine F)ᶜ := by
  obtain ⟨z, h⟩ := exists_irrational em C
  exact dense_superset (dense_translate em C z) (translate_irrational h)

theorem disjoint_dense :
    let D := rationalLine F
    D ∩ Dᶜ = ∅ ∧ DenseSet D ∧ DenseSet Dᶜ ∧
    interior D = ∅ ∧ interior Dᶜ = ∅ ∧ frontier D = Set.univ ∧ frontier Dᶜ = Set.univ :=
  ⟨disjoint_iff.mpr (fun _ a b => b a), dense_rationals em C, dense_irrationals em C,
    dense_pair em (dense_rationals em C) (dense_irrationals em C)⟩

/-- Ejemplo no vacuo de §15.8.11. Basta enumerar un subconjunto denso
del complemento, aunque la recta completa no admita enumeración. -/
theorem rational_sides (x : El F) : BothSides (rationalLine F) x := by
  obtain ⟨z, h⟩ := exists_irrational em C
  have t := dense_sides em C (A := rationalLine F) (x := x)
    (fun _ a => a) sub_closure (rational_enumeration F) (translate_irrational h)
    (fun y _ => dense_points.mp (dense_translate em C z) y) (translate_enumeration z)
  exact t.mp ⟨dense_points.mp (dense_rationals em C) x, dense_points.mp (dense_irrationals em C) x⟩

end

end TratadoAnalisis.Chapter15
