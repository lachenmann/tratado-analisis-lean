import TratadoAnalisis.Chapter13.Bolzano
import TratadoAnalisis.Chapter0.SetOrders

/-! §13.12. Los límites de las envolventes son los extremos del conjunto
de límites de subsucesiones. Todos los extremos se toman en el cuerpo. -/

namespace TratadoAnalisis.Chapter13

universe u

open Chapter12
open Foundations.RelationalFunctions Chapter0.SetOrders

noncomputable section

variable {F : OrderedFieldData.{u}}

variable {a b c : RealSeq F} {x y z : El F}
variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

theorem tail_approximation (h : Bounded a) (N : Nat) (e : 0 < x) :
    ∃ m n, N ≤ m ∧ N ≤ n ∧
      (lower em C h.2 N ≤ a m ∧ a m < lower em C h.2 N + x) ∧
      (upper C h.1 N - x < a n ∧ a n ≤ upper C h.1 N) := by
  obtain ⟨m, hm, l⟩ := approach_lower em C h.2 (lt_plus (lower em C h.2 N) e)
  obtain ⟨n, hn, r⟩ := approach_upper em C h.1 (sub_small (upper C h.1 N) e)
  exact ⟨m, n, hm, hn, ⟨lower_le em C _ hm, l⟩, r, le_upper C _ hn⟩

theorem extreme_order (h : Bounded a) : limInf em C h ≤ limSup em C h :=
  limit_order em (tends_lower em C h) (tends_upper em C h)
    (Eventual.all fun n => le_trans (enclose em C h n).1 (enclose em C h n).2)

theorem cluster_confined (h : Bounded a) (t : Cluster a x) :
    limInf em C h ≤ x ∧ x ≤ limSup em C h := by
  obtain ⟨φ, hφ⟩ := t
  have sub (s : RealSeq F) : Subsequence s (extract s φ) := ⟨φ, rfl⟩
  have k (i : Nat) : extract (lower em C h.2) φ i ≤ extract a φ i ∧
      extract a φ i ≤ extract (upper C h.1) φ i := by
    obtain ⟨n, hn⟩ := φ.total i
    rw [extract_at _ hn, extract_at _ hn, extract_at _ hn]
    exact enclose em C h n
  exact ⟨limit_order em ((sub _).tends (tends_lower em C h)) hφ
    (Eventual.all fun i => (k i).1), limit_order em hφ ((sub _).tends (tends_upper em C h))
    (Eventual.all fun i => (k i).2)⟩

theorem limInf_cluster (h : Bounded a) : Cluster a (limInf em C h) := by
  apply (cluster_iff_visits em C).mpr
  intro ε e N
  obtain ⟨K, t⟩ := (tends_lower em C h).above (sub_small _ e)
  let j := K + N
  obtain ⟨m, _, hm, _, ⟨l, r⟩, _⟩ := tail_approximation em C h j e
  have k : lower em C h.2 j ≤ limInf em C h := le_upper C _ (Nat.zero_le j)
  exact ⟨m, le_trans (Nat.le_add_left _ _) hm, (error_lt _ _ _).mpr
    ⟨lt_of_lt_of_le (t j (Nat.le_add_right _ _)) l, lt_of_lt_of_le r ((translate _ _ ε).mpr k)⟩⟩

theorem limSup_cluster (h : Bounded a) : Cluster a (limSup em C h) := by
  apply (cluster_iff_visits em C).mpr
  intro ε e N
  obtain ⟨K, t⟩ := (tends_upper em C h).below (lt_plus _ e)
  let j := K + N
  obtain ⟨_, n, _, hn, _, l, r⟩ := tail_approximation em C h j e
  have k : limSup em C h ≤ upper C h.1 j := lower_le em C _ (Nat.zero_le j)
  have d : limSup em C h - ε ≤ upper C h.1 j - ε := (translate _ _ (-ε)).mpr k
  exact ⟨n, le_trans (Nat.le_add_left _ _) hn, (error_lt _ _ _).mpr
    ⟨lt_of_le_of_lt d l, lt_of_le_of_lt r (t j (Nat.le_add_right _ _))⟩⟩

theorem limitPoints_extrema (h : Bounded a) :
    IsMinimum (relationGraph F.S F.S F.ord) (limitPoints a) (limInf em C h).val ∧
    IsMaximum (relationGraph F.S F.S F.ord) (limitPoints a) (limSup em C h).val := by
  refine ⟨⟨mem_limitPoints.mpr (limInf_cluster em C h), ?_⟩,
    ⟨mem_limitPoints.mpr (limSup_cluster em C h), ?_⟩⟩
  · intro v hv
    obtain ⟨x, rfl, t⟩ := (ZFSet.mem_sep.mp hv).2
    exact mem_relationGraph_iff.mpr ⟨(limInf em C h).mem, x.mem, (cluster_confined em C h t).1⟩
  · intro v hv
    obtain ⟨x, rfl, t⟩ := (ZFSet.mem_sep.mp hv).2
    exact mem_relationGraph_iff.mpr ⟨x.mem, (limSup em C h).mem, (cluster_confined em C h t).2⟩

theorem extreme_values (h : Bounded a) (hx : a ⟶ᵣ x) :
    limInf em C h = x ∧ limSup em C h = x := by
  have eq (y : El F) (t : Cluster a y) : y = x := by
    have m := mem_limitPoints.mpr t
    rw [limitPoints_singleton em hx, ZFSet.mem_singleton] at m
    exact El.ext m
  exact ⟨eq _ (limInf_cluster em C h), eq _ (limSup_cluster em C h)⟩

theorem convergence_extremes (h : Bounded a) :
    (Converges a ↔ limInf em C h = limSup em C h) ∧
    (Converges a ↔ ∃ v : ZFSet.{u}, limitPoints a = {v}) := by
  have singleton (v : ZFSet.{u}) (e : limitPoints a = {v}) : limInf em C h = limSup em C h := by
    have l := (limitPoints_extrema em C h).1.1
    have r := (limitPoints_extrema em C h).2.1
    rw [e, ZFSet.mem_singleton] at l r
    exact El.ext (l.trans r.symm)
  refine ⟨⟨?_, fun e => ⟨_, tends_of_extremes em C h e⟩⟩,
    ⟨fun ⟨_, k⟩ => ⟨_, limitPoints_singleton em k⟩, ?_⟩⟩
  · rintro ⟨x, k⟩
    obtain ⟨l,r⟩ := extreme_values em C h k
    exact l.trans r.symm
  · rintro ⟨v, e⟩
    exact ⟨_, tends_of_extremes em C h (singleton v e)⟩

theorem extremes_congr (ha : Bounded a) (hb : Bounded b) (h : Agree a b) :
    limInf em C ha = limInf em C hb ∧ limSup em C ha = limSup em C hb :=
  ⟨le_antisymm (cluster_confined em C ha (h.cluster_iff.mpr (limInf_cluster em C hb))).1
    (cluster_confined em C hb (h.cluster_iff.mp (limInf_cluster em C ha))).1,
   le_antisymm (cluster_confined em C hb (h.cluster_iff.mp (limSup_cluster em C ha))).2
    (cluster_confined em C ha (h.cluster_iff.mpr (limSup_cluster em C hb))).2⟩

end

end TratadoAnalisis.Chapter13
