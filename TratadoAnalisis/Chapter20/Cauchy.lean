import TratadoAnalisis.Chapter20.Lagrange

/-! §20.4. La igualdad de productos precede a la división por incrementos. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {f g : RFun (closedSegment a b)}

def crossFun (h : a ≤ b) (f g : RFun (closedSegment a b)) :=
  subFun (scaleFun (increment h g) f) (scaleFun (increment h f) g)

theorem cross_endpoints (h : a ≤ b) (f g : RFun (closedSegment a b)) :
    crossFun h f g (lo h) = crossFun h f g (hi h) := by
  have e : increment h f * (g (hi h) - g (lo h)) = increment h g * (f (hi h) - f (lo h)) :=
    times_comm _ _
  rw [times_minus, times_minus] at e
  apply plus_cancel (z := increment h f * g (lo h))
  change (increment h g * f (lo h) - increment h f * g (lo h)) + _ =
    (increment h g * f (hi h) - increment h f * g (hi h)) + _
  rw [minus_plus]
  apply plus_cancel (z := increment h g * f (hi h) - increment h g * f (lo h))
  rw [← e, plus_assoc _ (increment h f * g (lo h)), plus_comm (increment h f * g (lo h)),
    minus_plus, minus_plus, e, plus_comm, minus_plus]

theorem cross_cont (h : a ≤ b) (hf : Cont f) (hg : Cont g) : Cont (crossFun h f g) :=
  (hf.scale _).sub (hg.scale _)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em

theorem cross_deriv (h : a ≤ b) {p : Point (closedSegment a b)}
    (hf : Deriv f p L) (hg : Deriv g p M) :
    Deriv (crossFun h f g) p (increment h g * L - increment h f * M) :=
  (hf.scale em _).sub em (hg.scale em _)

include C

theorem cauchy_mean (h : a < b) (hf : Cont f) (hg : Cont g)
    (df : InteriorDiff f) (dg : InteriorDiff g) :
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b ∧
      ∃ L M, Deriv f p L ∧ Deriv g p M ∧ increment h.le f * M = increment h.le g * L := by
  have t : InteriorDiff (crossFun h.le f g) := by
    intro p hp
    obtain ⟨L, u⟩ := df p hp
    obtain ⟨M, v⟩ := dg p hp
    exact ⟨_, cross_deriv em h.le u v⟩
  obtain ⟨p, hp, k⟩ := rolle em C h (cross_cont h.le hf hg) t (cross_endpoints h.le f g)
  obtain ⟨L, u⟩ := df p hp
  obtain ⟨M, v⟩ := dg p hp
  exact ⟨p, hp, L, M, u, v, (diff_eq_zero ((cross_deriv em h.le u v).unique em k)).symm⟩

theorem cauchy_quotient (h : a < b) (hf : Cont f) (hg : Cont g)
    (df : InteriorDiff f) (dg : InteriorDiff g)
    (nz : ∀ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b →
      ∀ M, Deriv g p M → M ≠ 0) :
    ∃ k : increment h.le g ≠ 0, ∃ p : Point (closedSegment a b),
      p.val ∈ Chapter15.segment a b ∧ ∃ L M, Deriv f p L ∧ Deriv g p M ∧
        ∃ t : M ≠ 0, increment h.le f * recip _ k = L * recip _ t := by
  have k : increment h.le g ≠ 0 := by
    intro e
    obtain ⟨p, hp, t⟩ := rolle em C h hg dg (diff_eq_zero e).symm
    exact nz p hp _ t rfl
  obtain ⟨p, hp, L, M, u, v, eq⟩ := cauchy_mean em C h hf hg df dg
  have t := nz p hp M v
  refine ⟨k, p, hp, L, M, u, v, t, ?_⟩
  apply times_cancel t
  rw [div_cancel, times_swap, eq, times_comm (increment h.le g), times_swap, div_cancel]

end

end TratadoAnalisis.Chapter20
