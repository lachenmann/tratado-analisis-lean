import TratadoAnalisis.Chapter24.Uniform

/-! §24.5.4. La serie geométrica sobre el intervalo abierto completo. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter19 Chapter20 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {A B : RealSeq F} {a b c x y r t : El F}

/-- La continuidad en 1 de la potencia con índice N da un punto del intervalo
donde ese término aún supera a 1/2. -/
theorem geometric_not_uniform (F : OrderedFieldData.{u}) :
    ¬ UniformSummable (terms (constant 1) (0 : El F) (Chapter15.segment (-1) 1)) := by
  intro h
  obtain ⟨N, hN⟩ := h.terms _ (half_pos (pos_one F))
  let p : Point (Set.univ : Set (El F)) := ⟨1, trivial⟩
  obtain ⟨r, hr⟩ := continuous_power _ N p (halfRadius (unitRad F))
  have neg : (-1 : El F) < 0 := by
    have t := sub_small (0 : El F) (pos_one F)
    change 0 + -1 < (0 : El F) at t
    rwa [zero_plus] at t
  obtain ⟨x, hx, t⟩ := (endpoints (lt_trans neg (pos_one F))).2 r
  have a := hr ⟨x, trivial⟩ t
  change mag (powers x N - powers (1 : El F) N) < half 1 at a
  rw [power_one, dist_symm] at a
  have b := hN N le_rfl ⟨x, hx⟩
  change mag (1 * powers (x-0) N - 0) < half 1 at b
  rw [one_times, minus_zero x] at b
  have e := error_add a b
  rw [sub_chain, minus_zero, mag_one] at e
  exact lt_irrefl _ e

end

end TratadoAnalisis.Chapter24
