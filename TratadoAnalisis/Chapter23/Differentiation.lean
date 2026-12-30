import TratadoAnalisis.Chapter23.Integration
import TratadoAnalisis.Chapter20.Lipschitz

/-! §23.5.1–4. Control uniforme de incrementos y diferenciación con un anclaje. -/

namespace TratadoAnalisis.Chapter23

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D A B : Set (El F)}

open Chapter19 Chapter20

variable {a b L η : El F} {s : FunSeq (closedSegment a b)}
variable {d : FunSeq (Chapter15.segment a b)} {g : RFun (Chapter15.segment a b)}
variable {f : RFun (closedSegment a b)}

def DerivativeSeq (s : FunSeq (closedSegment a b)) (d : FunSeq (Chapter15.segment a b)) :=
  ∀ n (p : Point (Chapter15.segment a b)), Deriv (s n) ⟨p.val, segment_sub p.property⟩ (d n p)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem increment_control (hs : ∀ n, Cont (s n)) (hd : DerivativeSeq s d)
    {m n : Nat} (p : 0 ≤ η) (h : ∀ x, mag (d m x - d n x) ≤ η) :
    LipschitzWith (subFun (s m) (s n)) η := by
  have t (x : Point (closedSegment a b)) (hx : x.val ∈ Chapter15.segment a b) :
      Deriv (subFun (s m) (s n)) x (d m ⟨_, hx⟩ - d n ⟨_, hx⟩) :=
    (hd m ⟨_, hx⟩).sub em (hd n ⟨_, hx⟩)
  apply bounded_deriv_lipschitz em C ((hs m).sub (hs n)) (fun x hx => ⟨_, t x hx⟩) p
  intro x hx y hy
  rw [hy.unique em (t x hx)]
  exact h _

include em C in
theorem anchored_limit (hs : ∀ n, Cont (s n)) (hd : DerivativeSeq s d)
    (hg : UniformLimit d g) (c : Point (closedSegment a b)) (hc : atPoint s c ⟶ᵣ L) :
    ∃! f, UniformLimit s f ∧ f c = L := by
  have h : UniformCauchy s := by
    intro ε e
    obtain ⟨η, p, q⟩ := length_scale (le_trans c.property.1 c.property.2)
      ⟨half ε, half_pos e⟩
    obtain ⟨N, k⟩ := hg.cauchy _ p
    obtain ⟨M, t⟩ := hc.cauchy _ (half_pos e)
    refine ⟨max N M, fun n m hn hm x => ?_⟩
    have u := increment_control em C hs hd (m := n) (n := m) p.le
      (fun y => (k n m (le_trans (Nat.le_max_left _ _) hn)
        (le_trans (Nat.le_max_left _ _) hm) y).le)
    have v := t n m (le_trans (Nat.le_max_right _ _) hn) (le_trans (Nat.le_max_right _ _) hm)
    have w := error_add (lt_of_le_of_lt (u.oscillation x c) q) v
    change mag (((s n x - s m x) - (s n c - s m c)) + (s n c - s m c)) < ε at w
    rwa [minus_plus] at w
  obtain ⟨f, hf⟩ := (uniform_cauchy em C).mpr h
  exact ⟨f, ⟨hf, limit_unique em (hf.pointwise c) hc⟩, fun _ t => t.1.unique em hf⟩

include em C in
theorem limit_increment (hs : ∀ n, Cont (s n)) (hd : DerivativeSeq s d)
    (hf : Pointwise s f) {N : Nat} (p : 0 ≤ η)
    (h : ∀ m, N ≤ m → ∀ z, mag (d m z - d N z) ≤ η) :
    LipschitzWith (subFun f (s N)) η := by
  refine ⟨p, fun x y => ?_⟩
  have t := ((hf x).sub (tends_constant (s N x))).sub ((hf y).sub (tends_constant (s N y)))
  apply limit_order em t.absolute (tends_constant _)
  exact ⟨N, fun m hm => (increment_control em C hs hd p (h m hm)).2 x y⟩

theorem slope_control {f k : RFun D} (h : LipschitzWith (subFun f k) η)
    (x : Point D) (y : Point (puncture x)) : mag (slope f x y - slope k x y) ≤ η := by
  apply (Chapter12.scale _ _ (dist_pos (x := x.val) (y := y.val) y.property.2)).mp
  rw [← mag_mul, times_comm, times_minus, slope_spec, slope_spec]
  have t := h.2 ⟨_, y.property.1⟩ x
  change mag ((f ⟨_, y.property.1⟩ - k ⟨_, y.property.1⟩) - (f x - k x)) ≤ _ at t
  have e (u v w z : El F) : (u-v)-(w-z) = (u-w)-(v-z) := by
    change (u-v) + -(w-z) = (u-w) + -(v-z)
    rw [opp_diff, opp_diff, minus_sum, minus_sum, plus_comm v]
  rw [e]
  exact t

include em C in
theorem differentiate_limit (hs : ∀ n, Cont (s n)) (hd : DerivativeSeq s d)
    (hg : UniformLimit d g) (hf : UniformLimit s f) :
    Cont f ∧ ∀ p : Point (Chapter15.segment a b), Deriv f ⟨p.val, segment_sub p.property⟩ (g p) := by
  refine ⟨hf.cont hs, fun p => deriv_iff.mpr ⟨segment_acc p.property, fun ε => ?_⟩⟩
  let r := halfRadius (halfRadius ε)
  obtain ⟨M, hm⟩ := hg.cauchy _ r.property
  obtain ⟨J, hj⟩ := hg _ r.property
  let N := max M J
  have t := limit_increment em C hs hd hf.pointwise (N := N) r.property.le
    (fun m h z => (hm m N (le_trans (Nat.le_max_left _ _) h) (Nat.le_max_left _ _) z).le)
  let x : Point (closedSegment a b) := ⟨p.val, segment_sub p.property⟩
  obtain ⟨δ, hδ⟩ := (deriv_iff.mp (hd N p)).2 r
  refine ⟨δ, fun y hy => ?_⟩
  change mag (slope f x y - g p) < ε.val
  rw [← sub_chain (slope f x y) (slope (s N) x y) (g p),
    ← sub_chain (slope (s N) x y) (d N p) (g p)]
  exact error_add (lt_of_le_of_lt (slope_control t x y) (half_lt (half_pos ε.property)))
    (error_add (hδ y hy) (hj N (Nat.le_max_right _ _) p))

end

end TratadoAnalisis.Chapter23
