import TratadoAnalisis.Chapter13.Monotone

/-! §13.8. Criterio de Cauchy por las envolventes de las colas.
No se selecciona un umbral para cada precisión a la vez. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def IsCauchy (a : RealSeq F) : Prop :=
  ∀ ε : El F, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → mag (a m - a n) < ε

theorem Tends.cauchy (h : a ⟶ᵣ x) : IsCauchy a := by
  intro ε e
  obtain ⟨N, hN⟩ := h _ (half_pos e)
  refine ⟨N, fun m n hm hn => ?_⟩
  have k : mag (x - a n) < half ε := by
    rw [← opp_diff, mag_neg]
    exact hN n hn
  rw [← sub_chain (a m) x (a n)]
  exact error_add (hN m hm) k

theorem IsCauchy.bounded (h : IsCauchy a) : Bounded a := by
  obtain ⟨N, k⟩ := h 1 (pos_one F)
  exact bounded_near (x := a N) (y := 1) ⟨N, fun n hn => k n N hn le_rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

theorem width_zero (h : IsCauchy a) :
    upper C h.bounded.1 - lower em C h.bounded.2 ⟶ᵣ 0 := by
  let l := lower em C h.bounded.2
  let u := upper C h.bounded.1
  intro ε e
  obtain ⟨N, k⟩ := h _ (half_pos e)
  refine ⟨N, fun n hn => ?_⟩
  have w : l n ≤ u n := le_trans (enclose em C h.bounded n).1 (enclose em C h.bounded n).2
  change mag (u n - l n - 0) < ε
  rw [minus_zero, mag_of_nonneg ((sub_nonneg_iff _ _).mpr w)]
  apply lt_of_le_of_lt _ (half_lt e)
  rw [sub_le_iff, plus_comm]
  apply upper_le
  intro i hi
  apply (sub_le_iff _ _ _).mp
  apply le_lower
  intro j hj
  have t := (error_lt _ _ _).mp (k i j (le_trans hn hi) (le_trans hn hj))
  exact ((sub_lt_iff _ _ _).mpr t.2).le

theorem cauchy_limit (h : IsCauchy a) : a ⟶ᵣ limInf em C h.bounded := by
  apply tends_of_extremes
  have eq := limit_unique em ((tends_upper em C h.bounded).sub (tends_lower em C h.bounded))
    (width_zero em C h)
  have e := minus_plus (limSup em C h.bounded) (limInf em C h.bounded)
  rwa [eq, zero_plus] at e

include em C in
theorem cauchy_iff : Converges a ↔ IsCauchy a :=
  ⟨fun ⟨_, t⟩ => t.cauchy, fun h => ⟨_, cauchy_limit em C h⟩⟩

end

end TratadoAnalisis.Chapter13
