import TratadoAnalisis.Chapter20.Lagrange

/-! §20.5. Monotonía y signo de las derivadas interiores. -/

namespace TratadoAnalisis.Chapter20

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19

noncomputable section

variable {F : OrderedFieldData.{u}} {D E : Set (El F)} {a b c d L M : El F}

def Nondecreasing (f : RFun D) := ∀ u v : Point D, u.val < v.val → f u ≤ f v
def Nonincreasing (f : RFun D) := ∀ u v : Point D, u.val < v.val → f v ≤ f u
def Increasing (f : RFun D) := ∀ u v : Point D, u.val < v.val → f u < f v
def Decreasing (f : RFun D) := ∀ u v : Point D, u.val < v.val → f v < f u

def MonotoneFun (f : RFun D) := Nondecreasing f ∨ Nonincreasing f
def StrictMonotoneFun (f : RFun D) := Increasing f ∨ Decreasing f

variable {f : RFun (closedSegment a b)} {u v p : Point (closedSegment a b)}

def AllDeriv (f : RFun (closedSegment a b)) (P : El F → Prop) :=
  ∀ p : Point (closedSegment a b), p.val ∈ Chapter15.segment a b → ∀ d, Deriv f p d → P d

def SomeDerivBetween (f : RFun (closedSegment a b)) (P : El F → Prop) :=
  ∀ u v : Point (closedSegment a b), u.val < v.val →
    ∃ p : Point (closedSegment a b), p.val ∈ Chapter15.segment u.val v.val ∧
      ∃ d, Deriv f p d ∧ P d

theorem increment_sign (h : u.val < v.val) (e : f v - f u = d * (v.val - u.val)) :
    (f u ≤ f v ↔ 0 ≤ d) ∧ (f v ≤ f u ↔ d ≤ 0) ∧
    (f u < f v ↔ 0 < d) ∧ (f v < f u ↔ d < 0) := by
  have t := (sub_pos_iff _ _).mpr h
  have j : f v ≤ f u ↔ f v - f u ≤ 0 := by rw [sub_le_iff, zero_plus]
  have k : f v < f u ↔ f v - f u < 0 := by rw [sub_lt_iff, zero_plus]
  rw [← sub_nonneg_iff (f v) (f u), j, ← sub_pos_iff (f v) (f u), k, e]
  rw [← Chapter12.scale 0 d t, ← Chapter12.scale d 0 t, ← scale_lt 0 d t,
    ← scale_lt d 0 t, zero_times]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em

theorem nondecreasing_deriv (h : Nondecreasing f) (hp : p.val ∈ Chapter15.segment a b)
    (hd : Deriv f p d) : 0 ≤ d := by
  have k := right_slope_limit hd (interior_sides (segment_interior hp)).2
  exact HasLimit.order em (limit_const _ k.1 0) k
    ⟨unitRad F, fun x _ _ => (slope_right_sign f p ⟨_, x.property.1⟩ x.property.2).1.mpr
      (h p ⟨_, x.property.1.1⟩ x.property.2)⟩

theorem nonincreasing_deriv (h : Nonincreasing f) (hp : p.val ∈ Chapter15.segment a b)
    (hd : Deriv f p d) : d ≤ 0 := by
  have k := right_slope_limit hd (interior_sides (segment_interior hp)).2
  exact HasLimit.order em k (limit_const _ k.1 0)
    ⟨unitRad F, fun x _ _ => (slope_right_sign f p ⟨_, x.property.1⟩ x.property.2).2.mpr
      (h p ⟨_, x.property.1.1⟩ x.property.2)⟩

include C

theorem monotonicity (hf : Cont f) (hd : InteriorDiff f) :
    (AllDeriv f (fun t => 0 ≤ t) → Nondecreasing f) ∧
    (AllDeriv f (fun t => t ≤ 0) → Nonincreasing f) ∧
    (AllDeriv f (fun t => 0 < t) → Increasing f) ∧
    (AllDeriv f (fun t => t < 0) → Decreasing f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro h u v l
    obtain ⟨p, hp, d, t, e⟩ := mean_increment em C hf hd l
    have k := h p (sub_segment hp) d t
    obtain ⟨i, j, m, n⟩ := increment_sign l e
  · exact i.mpr k
  · exact j.mpr k
  · exact m.mpr k
  · exact n.mpr k

theorem zero_iff_constant (hf : Cont f) (hd : InteriorDiff f) :
    AllDeriv f (fun t => t = 0) ↔ ∀ u v, f u = f v := by
  constructor
  · intro h
    have pair (u v : Point (closedSegment a b)) (l : u.val ≤ v.val) : f u = f v := by
      rcases em (u.val = v.val) with t | t
      · exact congrArg f (Subtype.ext t)
      obtain ⟨p, hp, d, k, e⟩ := mean_increment em C hf hd (lt_of_le_of_ne l t)
      rw [h p (sub_segment hp) d k, zero_times] at e
      exact (diff_eq_zero e).symm
    intro u v
    rcases comparable u.val v.val with l | l
    · exact pair u v l
    · exact (pair v u l).symm
  · intro h p _ d k
    exact k.unique em ((deriv_const p k.acc (f p)).congr
      ⟨unitRad F, fun x _ _ => h p x⟩ rfl)

omit C in
theorem no_flat_segment (hp : p.val ∈ Chapter15.segment u.val v.val)
    (hd : Deriv f p d) (ne : d ≠ 0)
    (h : ∀ q : Point (closedSegment a b), q.val ∈ Chapter15.segment u.val v.val → f q = f u) :
    False := by
  obtain ⟨r, t⟩ := open_segment _ _ _ hp
  exact ne (hd.unique em ((deriv_const p hd.acc (f u)).congr
    ⟨r, fun x _ hx => (h x (t hx)).symm⟩ (h p hp).symm))

theorem increasing_iff (hf : Cont f) (hd : InteriorDiff f) :
    Increasing f ↔ AllDeriv f (fun t => 0 ≤ t) ∧ SomeDerivBetween f (fun t => 0 < t) := by
  constructor
  · intro h
    refine ⟨fun _ hp _ k => nondecreasing_deriv em (fun x y l => (h x y l).le) hp k, ?_⟩
    intro u v l
    obtain ⟨p, hp, d, k, e⟩ := mean_increment em C hf hd l
    exact ⟨p, hp, d, k, (increment_sign l e).2.2.1.mp (h u v l)⟩
  · rintro ⟨s, t⟩ u v l
    have h := (monotonicity em C hf hd).1 s
    apply lt_of_le_of_ne (h u v l)
    intro eq
    obtain ⟨p, hp, d, k, pos⟩ := t u v l
    apply no_flat_segment em hp k (ne_of_gt pos)
    exact fun q hq => le_antisymm (le_trans (h q v hq.2) (le_of_eq eq.symm)) (h u q hq.1)

theorem decreasing_iff (hf : Cont f) (hd : InteriorDiff f) :
    Decreasing f ↔ AllDeriv f (fun t => t ≤ 0) ∧ SomeDerivBetween f (fun t => t < 0) := by
  constructor
  · intro h
    refine ⟨fun _ hp _ k => nonincreasing_deriv em (fun x y l => (h x y l).le) hp k, ?_⟩
    intro u v l
    obtain ⟨p, hp, d, k, e⟩ := mean_increment em C hf hd l
    exact ⟨p, hp, d, k, (increment_sign l e).2.2.2.mp (h u v l)⟩
  · rintro ⟨s, t⟩ u v l
    have h := (monotonicity em C hf hd).2.1 s
    apply lt_of_le_of_ne (h u v l)
    intro eq
    obtain ⟨p, hp, d, k, pos⟩ := t u v l
    apply no_flat_segment em hp k (ne_of_lt pos)
    exact fun q hq => le_antisymm (h u q hq.1) (le_trans (le_of_eq eq.symm) (h q v hq.2))

end

end TratadoAnalisis.Chapter20
