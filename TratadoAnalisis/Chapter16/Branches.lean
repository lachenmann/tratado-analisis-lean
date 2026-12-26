import TratadoAnalisis.Chapter16.Lateral
import TratadoAnalisis.Chapter16.Pieces

/-! §16.5.7. Compatibilidad de las ramas y ejemplo con salto de cero a dos. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a L M : El F} {f : RFun D}
variable (em : ∀ p : Prop, p ∨ ¬p)

include em in
theorem branches_iff (h : LeftLimit f a L) (k : RightLimit f a M) :
    (∃ c, HasLimit f a c) ↔ L = M := by
  constructor
  · rintro ⟨c, t⟩
    obtain ⟨l, r⟩ := (both_sides em h.1 k.1).mp t
    exact (h.unique em l).trans (r.unique em k)
  · rintro rfl
    exact ⟨L, (both_sides em h.1 k.1).mpr ⟨h, k⟩⟩

theorem line_sides (a : El F) :
    a ∈ derived (leftDomain Set.univ a) ∧ a ∈ derived (rightDomain Set.univ a) := by
  constructor
  · apply acc_iff.mpr
    intro r
    obtain ⟨x, hx, k⟩ := ball_left a r
    exact ⟨x, ⟨trivial, k⟩, ne_of_lt k, hx⟩
  · apply acc_iff.mpr
    intro r
    obtain ⟨x, hx, k⟩ := ball_right a r
    exact ⟨x, ⟨trivial, k⟩, ne_of_gt k, hx⟩

def jump (F : OrderedFieldData.{u}) : RFun (Set.univ : Set (El F)) :=
  fun x => piece em (x.val < 0) 0 (1+1)

theorem jump_neg {x : Point (Set.univ : Set (El F))} (h : x.val < 0) :
    jump em F x = 0 := piece_yes em h _ _

theorem jump_nonneg {x : Point (Set.univ : Set (El F))} (h : 0 ≤ x.val) :
    jump em F x = 1+1 := piece_no em (not_lt_of_ge h) _ _

theorem jump_example (F : OrderedFieldData.{u}) :
    LeftLimit (jump em F) 0 0 ∧ RightLimit (jump em F) 0 (1+1) ∧
      ¬ ∃ L, HasLimit (jump em F) 0 L := by
  obtain ⟨l, r⟩ := line_sides (0 : El F)
  have h : LeftLimit (jump em F) 0 0 := by
    refine ⟨l, fun ε => ⟨unitRad F, fun x _ _ => ?_⟩⟩
    change jump em F ⟨x.val, trivial⟩ ∈ ball 0 ε
    rw [jump_neg em (show x.val < 0 from x.property.2)]
    exact center _ _
  have k : RightLimit (jump em F) 0 (1+1) := by
    refine ⟨r, fun ε => ⟨unitRad F, fun x _ _ => ?_⟩⟩
    change jump em F ⟨x.val, trivial⟩ ∈ ball (1+1) ε
    rw [jump_nonneg em (show 0 < x.val from x.property.2).le]
    exact center _ _
  exact ⟨h, k, fun t => ne_of_lt (two_pos F) ((branches_iff em h k).mp t)⟩

theorem jump_change_point {g : RFun (Set.univ : Set (El F))}
    (h : ∀ x, x.val ≠ (0 : El F) → g x = jump em F x) : ¬ ∃ L, HasLimit g 0 L := by
  rintro ⟨L, t⟩
  exact (jump_example em F).2.2 ⟨L, (change_point h).mp t⟩

end

end TratadoAnalisis.Chapter16
