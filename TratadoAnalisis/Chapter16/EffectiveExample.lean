import TratadoAnalisis.Chapter16.Center
import TratadoAnalisis.Chapter16.Branches

/-! §§16.4–5. Un dominio efectivo propio puede recuperar un límite. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

variable (em : ∀ p : Prop, p ∨ ¬p)

/-- El umbral 1 conserva la rama izquierda del salto y descarta la derecha. -/
theorem jump_effective (F : OrderedFieldData.{u}) :
    effective (jump em F) (below 1) = leftDomain Set.univ 0 := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨hx, k⟩
    refine ⟨hx, ?_⟩
    rcases split_lt em x 0 with t | t
    · exact t
    rw [jump_nonneg em t] at k
    exact (lt_asymm (lt_plus (1 : El F) (pos_one F)) k).elim
  · intro h
    refine ⟨h.1, ?_⟩
    rw [jump_neg em (show x < 0 from h.2)]
    exact pos_one F

theorem jump_restricted (F : OrderedFieldData.{u}) :
    HasLimit (innerFun (jump em F) (below 1)) 0 0 := by
  have h : (0 : El F) ∈ derived (effective (jump em F) (below 1)) := by
    rw [jump_effective]
    exact (line_sides _).1
  refine (limit_const _ h 0).congr ⟨unitRad F, fun x _ _ => ?_⟩
  have t := (Set.ext_iff.mp (jump_effective em F) x.val).mp x.property
  exact (jump_neg em (x := ⟨x.val, trivial⟩) t.2).symm

/-- El límite interior sobre T basta aunque no exista límite sobre la recta. -/
theorem effective_example (F : OrderedFieldData.{u}) :
    (¬ ∃ L, HasLimit (jump em F) 0 L) ∧
    HasLimit (innerFun (jump em F) (below 1)) 0 0 ∧
    HasLimit (composeFun (E := below 1) (fun x => x.val) (jump em F)) 0 0 := by
  have ha : (0 : El F) ∈ derived (below 1) := open_acc (open_below _) (pos_one F)
  exact ⟨(jump_example em F).2.2, jump_restricted em F,
    compose_center em (jump_restricted em F) (limit_id _ ha) ⟨pos_one F, rfl⟩⟩

end

end TratadoAnalisis.Chapter16
