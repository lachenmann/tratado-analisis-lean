import TratadoAnalisis.Chapter20.Monotone

/-! §20.6. Cotas bilaterales de incrementos y caracterización de las constantes de Lipschitz. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def LipschitzWith (f : RFun D) (L : El F) :=
  0 ≤ L ∧ ∀ x y : Point D, mag (f x - f y) ≤ L * mag (x.val - y.val)

def Lipschitz (f : RFun D) := ∃ L, LipschitzWith f L

variable {g : RFun D} {p : Point D} {f : RFun (closedSegment a b)}

theorem LipschitzWith.uniform (h : LipschitzWith g L) : Uniform g :=
  uniform_of_lipschitz h.1 h.2

theorem LipschitzWith.zero (h : LipschitzWith g 0) (x y : Point D) : g x = g y := by
  have t := h.2 x y
  rw [zero_times] at t
  apply diff_eq_zero
  exact le_antisymm (le_trans (sides _).2 t) (by
    have k := ((mag_le _ _).mp t).1
    have e : -(0 : El F) = 0 := (neg_eq (plus_zero (0 : El F))).symm
    rwa [e] at k)

theorem span_bound (x y : Point (closedSegment a b)) :
    mag (x.val - y.val) ≤ b - a := by
  have upper (u v : Point (closedSegment a b)) : u.val - v.val ≤ b - a := by
    apply (minus_le _ _ _ _).mpr
    exact add_le_add_el u.property.2 v.property.1
  rcases comparable y.val x.val with h | h
  · rw [mag_of_nonneg ((sub_nonneg_iff _ _).mpr h)]
    exact upper x y
  · rw [dist_symm, mag_of_nonneg ((sub_nonneg_iff _ _).mpr h)]
    exact upper y x

theorem LipschitzWith.oscillation (h : LipschitzWith f L) (x y : Point (closedSegment a b)) :
    mag (f x - f y) ≤ L * (b-a) :=
  le_trans (h.2 x y) (mul_left (span_bound x y) h.1)

theorem LipschitzWith.endpoint (h : LipschitzWith f L) (k : a ≤ b)
    (x : Point (closedSegment a b)) :
    f (lo k) - L * (b-a) ≤ f x ∧ f x ≤ f (lo k) + L * (b-a) := by
  obtain ⟨l, r⟩ := (mag_le _ _).mp (h.oscillation x (lo k))
  have u := (translate _ _ (f (lo k))).mpr l
  rw [minus_plus, plus_comm] at u
  have v := (sub_le_iff _ _ _).mp r
  rw [plus_comm] at v
  exact ⟨u, v⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em

theorem LipschitzWith.deriv_bound (h : LipschitzWith g L) (k : Deriv g p d) :
    mag d ≤ L := by
  apply HasLimit.order em (HasLimit.absolute k) (limit_const _ k.1 L)
  refine ⟨unitRad F, fun x ne _ => ?_⟩
  change mag (slope g p x) ≤ L
  apply (Chapter12.scale _ _ (dist_pos ne)).mp
  rw [← mag_mul, times_comm, slope_spec]
  exact h.2 ⟨_, x.property.1⟩ p

include C

theorem increment_bounds (hf : Cont f) (hd : InteriorDiff f)
    (hb : AllDeriv f (fun t => L ≤ t ∧ t ≤ M)) {u v : Point (closedSegment a b)}
    (l : u.val < v.val) :
    L * (v.val - u.val) ≤ f v - f u ∧ f v - f u ≤ M * (v.val - u.val) := by
  obtain ⟨q, hq, t, ht, e⟩ := mean_increment em C hf hd l
  obtain ⟨j, k⟩ := hb q (sub_segment hq) t ht
  have p := ((sub_pos_iff _ _).mpr l).le
  rw [e]
  exact ⟨mul_le_el j p, mul_le_el k p⟩

theorem bounded_deriv_lipschitz (hf : Cont f) (hd : InteriorDiff f) (hL : 0 ≤ L)
    (hb : AllDeriv f (fun t => mag t ≤ L)) : LipschitzWith f L := by
  have pair (u v : Point (closedSegment a b)) (l : u.val ≤ v.val) :
      mag (f v - f u) ≤ L * mag (v.val - u.val) := by
    rcases em (u.val = v.val) with k | k
    · rw [show v = u from Subtype.ext k.symm, sub_same, sub_same, mag_zero, times_zero]
    obtain ⟨q, hq, t, ht, e⟩ := mean_increment em C hf hd (lt_of_le_of_ne l k)
    rw [e, mag_mul]
    exact mul_le_el (hb q (sub_segment hq) t ht) (mag_pos _)
  refine ⟨hL, fun x y => ?_⟩
  rcases comparable y.val x.val with l | l
  · exact pair y x l
  · rw [dist_symm, dist_symm x.val]
    exact pair x y l

theorem lipschitz_iff (hf : Cont f) (hd : InteriorDiff f) (hL : 0 ≤ L) :
    LipschitzWith f L ↔ AllDeriv f (fun t => mag t ≤ L) :=
  ⟨fun h _ _ _ k => h.deriv_bound em k, bounded_deriv_lipschitz em C hf hd hL⟩

end

end TratadoAnalisis.Chapter20
