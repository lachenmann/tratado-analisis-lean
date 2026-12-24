import TratadoAnalisis.Chapter13.Extraction

/-! §13.10. Puntos límite, visitas tardías y conjunto de límites de subsucesiones. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open AbstractCompleteness.Manual0008 AbstractCompleteness.AbsoluteValue
open AbstractCompleteness.Chapter04Intervals

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}

def Cluster (a : RealSeq F) (x : El F) := ∃ φ, extract a φ ⟶ᵣ x

def Visits (a : RealSeq F) (x : El F) :=
  ∀ ε : El F, 0 < ε → ∀ N : Nat, ∃ n, N ≤ n ∧ mag (a n - x) < ε

def limitPoints (a : RealSeq F) :=
  ZFSet.sep (fun v => ∃ x : El F, v = x.val ∧ Cluster a x) F.S

theorem cluster_iff_subsequence : Cluster a x ↔ ∃ b, Subsequence a b ∧ b ⟶ᵣ x := by
  constructor
  · rintro ⟨φ, t⟩
    exact ⟨_, ⟨φ, rfl⟩, t⟩
  · rintro ⟨_, ⟨φ, rfl⟩, t⟩
    exact ⟨φ, t⟩

theorem Tends.cluster (h : a ⟶ᵣ x) : Cluster a x :=
  cluster_iff_subsequence.mpr ⟨a, Subsequence.refl a, h⟩

theorem mem_limitPoints : x.val ∈ limitPoints a ↔ Cluster a x := by
  refine ⟨fun h => ?_, fun h => ZFSet.mem_sep.mpr ⟨x.mem, x, rfl, h⟩⟩
  obtain ⟨y, e, k⟩ := (ZFSet.mem_sep.mp h).2
  exact (El.ext e).symm ▸ k

theorem Cluster.visits (h : Cluster a x) : Visits a x := by
  obtain ⟨φ, l⟩ := h
  intro ε e N
  obtain ⟨K, t⟩ := l ε e
  obtain ⟨n, hn⟩ := φ.total (K+N)
  have k : mag (extract a φ (K+N) - x) < ε := t (K+N) (Nat.le_add_right _ _)
  rw [extract_at _ hn] at k
  exact ⟨n, φ.cofinal hn (Nat.le_add_left _ _), k⟩

theorem Agree.extract (h : Agree a b) (φ : Selector.{u}) :
    Agree (Chapter13.extract a φ) (Chapter13.extract b φ) := by
  obtain ⟨N, t⟩ := h
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨n, k⟩ := φ.total i
  exact (extract_at a k).trans ((t n (φ.cofinal k hi)).trans (extract_at b k).symm)

theorem Agree.cluster_iff (h : Agree a b) : Cluster a x ↔ Cluster b x :=
  exists_congr fun φ => (h.extract φ).tends_iff

theorem Agree.limitPoints_eq (h : Agree a b) : limitPoints a = limitPoints b := by
  apply ZFSet.ext
  intro v
  constructor
  · intro t
    obtain ⟨x, rfl, hx⟩ := (ZFSet.mem_sep.mp t).2
    exact mem_limitPoints.mpr (h.cluster_iff.mp hx)
  · intro t
    obtain ⟨x, rfl, hx⟩ := (ZFSet.mem_sep.mp t).2
    exact mem_limitPoints.mpr (h.cluster_iff.mpr hx)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem cluster_iff_visits : Cluster a x ↔ Visits a x := by
  refine ⟨Cluster.visits, fun h => ?_⟩
  let P := fun k n => mag (a n - x) < radius F k
  obtain ⟨φ, hp⟩ := least_selector.{u} em (P := P) (fun k => h _ (radius_pos F k))
  refine ⟨φ, fun ε e => ?_⟩
  apply ((radius_zero em C).below e).mono
  intro k t
  obtain ⟨n, hn⟩ := φ.total k
  rw [extract_at _ hn]
  exact lt_trans (picks_hit ((hp k n).mp hn)) t

include em in
theorem limitPoints_singleton (h : a ⟶ᵣ x) : limitPoints a = {x.val} := by
  apply ZFSet.ext
  intro v
  rw [ZFSet.mem_singleton]
  constructor
  · intro hv
    obtain ⟨y, rfl, ⟨φ, t⟩⟩ := (ZFSet.mem_sep.mp hv).2
    have sub : Subsequence a (extract a φ) := ⟨φ, rfl⟩
    exact congrArg El.val (limit_unique em t (sub.tends h))
  · rintro rfl
    exact mem_limitPoints.mpr h.cluster

include em in
theorem cluster_bounds (h : Cluster a x) (l : ∀ n, y ≤ a n) (r : ∀ n, a n ≤ z) :
    y ≤ x ∧ x ≤ z := by
  obtain ⟨φ, t⟩ := h
  have k : ∀ i, y ≤ extract a φ i ∧ extract a φ i ≤ z := by
    intro i
    obtain ⟨n, hn⟩ := φ.total i
    rw [extract_at _ hn]
    exact ⟨l n, r n⟩
  exact ⟨limit_order em (tends_constant y) t (Eventual.all fun i => (k i).1),
    limit_order em t (tends_constant z) (Eventual.all fun i => (k i).2)⟩

include em in
theorem limitPoints_bounded (h : Bounded a) :
    ∃ M : El F, 0 ≤ M ∧ limitPoints a ⊆ closedInterval F.S F.ord (-M).val M.val := by
  obtain ⟨M, hm, k⟩ := bounded_iff.mp h
  refine ⟨M, hm, fun v hv => ?_⟩
  obtain ⟨x, rfl, hx⟩ := (ZFSet.mem_sep.mp hv).2
  exact ZFSet.mem_sep.mpr ⟨x.mem, cluster_bounds em hx (fun n => ((mag_le _ _).mp (k n)).1)
    (fun n => ((mag_le _ _).mp (k n)).2)⟩

end

end TratadoAnalisis.Chapter13
