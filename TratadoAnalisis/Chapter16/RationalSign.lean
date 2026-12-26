import TratadoAnalisis.Chapter16.Sequential
import TratadoAnalisis.Chapter16.Pieces

/-! §16.2.5. Ejemplo sobre la copia racional. Las dos ramas del signo
impiden un límite en cero para todo candidato real. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

def rationalSign (F : OrderedFieldData.{u}) : RFun (rationalLine F) :=
  fun x => piece em (0 < x.val) 1 (-1)

theorem rationalSign_pos {x : Point (rationalLine F)} (p : 0 < x.val) :
    rationalSign em F x = 1 := piece_yes em p _ _

theorem rationalSign_nonpos {x : Point (rationalLine F)} (p : x.val ≤ 0) :
    rationalSign em F x = -1 := piece_no em (not_lt_of_ge p) _ _

include em C

theorem rational_neighbors (a : El F) (r : Rad F) :
    (∃ x : Point (rationalLine F), a < x.val ∧ x.val ∈ ball a r) ∧
    (∃ y : Point (rationalLine F), y.val < a ∧ y.val ∈ ball a r) := by
  have l := sub_small a r.property
  have t := lt_plus a r.property
  obtain ⟨p, hp, k⟩ := complete_dense em C _ _ t
  obtain ⟨q, hq, m⟩ := complete_dense em C _ _ l
  exact ⟨⟨⟨j F p, p, rfl⟩, hp, mem_ball.mpr ⟨lt_trans l hp, k⟩⟩,
    ⟨⟨j F q, q, rfl⟩, m, mem_ball.mpr ⟨hq, lt_trans m t⟩⟩⟩

theorem rational_acc (a : El F) : a ∈ derived (rationalLine F) := by
  apply acc_iff.mpr
  intro r
  obtain ⟨x, hx, k⟩ := (rational_neighbors em C a r).1
  exact ⟨x.val, x.property, ne_of_gt hx, k⟩

theorem rationalSign_no_limit (L : El F) : ¬ HasLimit (rationalSign em F) 0 L := by
  intro h
  obtain ⟨r, k⟩ := h.2 (unitRad F)
  obtain ⟨⟨x, p, b⟩, ⟨y, q, c⟩⟩ := rational_neighbors em C 0 r
  have m : rationalSign em F x < L + 1 := (mem_ball.mp (k x (ne_of_gt p) b)).2
  have n : L - 1 < rationalSign em F y := (mem_ball.mp (k y (ne_of_lt q) c)).1
  rw [rationalSign_pos em p] at m
  rw [rationalSign_nonpos em q.le] at n
  have pos : 0 < L := (translate_lt _ _ 1).mp ((zero_plus _).trans_lt m)
  have neg : L < 0 := (translate_lt _ _ (-1)).mp (n.trans_eq (zero_plus _).symm)
  exact lt_asymm pos neg

theorem rationalSign_counterexample (L : El F) :
    ∃ s : RealSeq F, ∃ hs : Admissible (rationalLine F) 0 s,
      ¬ mapSeq (rationalSign em F) s hs.inDomain ⟶ᵣ L :=
  enumerated_counterexample em C (rational_acc em C 0) (rational_enumeration F)
    (rationalSign_no_limit em C L)

end

end TratadoAnalisis.Chapter16
