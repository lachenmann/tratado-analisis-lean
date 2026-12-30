import TratadoAnalisis.Chapter20.Taylor
import TratadoAnalisis.Chapter20.Monotone

/-! §§20.8.8–9. Cota del resto y estimación de Peano por el orden inmediatamente inferior. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

variable {f : Nat → RFun (closedSegment a b)} {n : Nat}
variable {p q r : Point (closedSegment a b)}

theorem between_ball {x y z : El F} {s : Rad F} (k : StrictBetween x y z)
    (b : y ∈ ball x s) : z ∈ ball x s := by
  obtain ⟨l, u⟩ := mem_ball.mp b
  rcases k with h | h
  · exact mem_ball.mpr ⟨lt_trans (sub_small x s.property) h.1, lt_trans h.2 u⟩
  · exact mem_ball.mpr ⟨lt_trans l h.1, lt_trans h.2 (lt_plus x s.property)⟩

theorem cancel_increment (h : a = b + d) : a - b = d := by
  apply plus_cancel (z := b)
  rw [minus_plus, h, plus_comm]

theorem subtract_increments (a b c : El F) : a + b - (a + c) = b - c := by
  apply plus_cancel (z := a+c)
  rw [minus_plus, plus_comm a c, ← plus_assoc, minus_plus, plus_comm]

theorem minus_times (x y z : El F) : (x - y) * z = x*z - y*z := by
  rw [times_comm, times_minus, times_comm z x, times_comm z y]

theorem mag_term (t x : El F) (n : Nat) :
    mag (t * invFac F n * powers x n) = mag t * invFac F n * powers (mag x) n := by
  rw [mag_mul, mag_mul, mag_of_nonneg (invFac_pos F n).le, power_mag]

variable (em : ∀ t : Prop, t ∨ ¬t) (C : Complete F)
include em C

theorem taylor_bound (h : DiffChain f n) (hd : InteriorDiff (f n))
    (hM : 0 ≤ M) (hb : AllDeriv (f n) (fun t => mag t ≤ M))
    (p q : Point (closedSegment a b)) :
    mag (f 0 q - taylorPiece _ f p n q) ≤
      M * invFac F (n+1) * powers (mag (q.val-p.val)) (n+1) := by
  rcases em (q.val = p.val) with e | e
  · rw [show q = p from Subtype.ext e, taylor_center, sub_same, mag_zero]
    exact le_trans (show 0 ≤ 0 * powers (mag (p.val-p.val)) (n+1) by rw [zero_times])
      (mul_le_el (show 0 ≤ M * invFac F (n+1) by
        have t := mul_le_el hM (invFac_pos F (n+1)).le
        rwa [zero_times] at t) (power_nn (mag_pos _) _))
  obtain ⟨r, hr, t, dt, eq⟩ := taylor_lagrange em C h hd e
  rw [cancel_increment eq, mag_term]
  exact mul_le_el (mul_le_el (hb r (strict_interior hr) t dt) (invFac_pos _ _).le)
    (power_nn (mag_pos _) _)

theorem peano_identity (h : DiffChain f (n+1)) (ne : q.val ≠ p.val) :
    ∃ r : Point (closedSegment a b), StrictBetween p.val q.val r.val ∧
      f 0 q - taylorPiece _ f p (n+1) q =
        (f (n+1) r - f (n+1) p) * invFac F (n+1) * powers (q.val - p.val) (n+1) := by
  have hd : InteriorDiff (f n) := fun r hr => ⟨_, h.step n (Nat.lt_succ_self n) r hr⟩
  obtain ⟨r, hr, d, dt, e⟩ := taylor_lagrange em C h.prev hd ne
  have k := dt.unique em (h.step n (Nat.lt_succ_self n) r (strict_interior hr))
  refine ⟨r, hr, ?_⟩
  rw [k] at e
  rw [e, piece_step, addFun, subtract_increments, minus_times, minus_times]
  change _ - f (n+1) p * (invFac F (n+1) * powers _ (n+1)) = _
  rw [← times_assoc (f (n+1) p)]

theorem taylor_peano (h : DiffChain f (n+1)) (p : Point (closedSegment a b)) (ε : Rad F) :
    ∃ δ : Rad F, ∀ q : Point (closedSegment a b), 0 < mag (q.val - p.val) →
      mag (q.val - p.val) < δ.val →
      mag (f 0 q - taylorPiece _ f p (n+1) q) < ε.val * powers (mag (q.val - p.val)) (n+1) := by
  let ρ : Rad F := ⟨_, mul_pos_el ε.property (fac_positive F (n+1))⟩
  obtain ⟨δ, k⟩ := h.cont (n+1) le_rfl p ρ
  refine ⟨δ, fun q l b => ?_⟩
  have ne : q.val ≠ p.val := by
    intro e
    rw [e, sub_same, mag_zero] at l
    exact lt_irrefl _ l
  obtain ⟨r, hr, e⟩ := peano_identity em C h ne
  have t : mag (f (n+1) r - f (n+1) p) < ε.val * facReal F (n+1) := k r (between_ball hr b)
  have j := (scale_lt _ _ (invFac_pos F (n+1))).mpr t
  rw [times_swap ε.val, invFac, div_cancel] at j
  rw [e, mag_term]
  exact (scale_lt _ _ (power_pos l (n+1))).mpr j

end

end TratadoAnalisis.Chapter20
