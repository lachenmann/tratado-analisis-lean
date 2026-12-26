import TratadoAnalisis.Chapter14.RootLimits
import TratadoAnalisis.Chapter14.Absolute

/-! §§14.9.6, 14.12. Criterios de la raíz por límite y límite superior finito. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

theorem root_upper_test (p : 0 < x) (k : x < 1)
    (e : Eventual (fun n => roots em C a n ≤ x)) : Absolute a := by
  have t := (geometric_iff em C (x := x)).mpr (by rwa [mag_of_nonneg p.le])
  apply domination em C _ t
  apply (positive_indices.and e).mono
  rintro (_ | n) ⟨hn, b⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · rw [← roots_pow em C a n]
    exact power_le (roots_nn em C a _) b _

theorem roots_of_null (t : a ⟶ᵣ 0) :
    Eventual (fun n => roots em C a n ≤ 1) := by
  apply (positive_indices.and (t 1 (pos_one F))).mono
  rintro (_ | n) ⟨hn, h⟩
  · exact (Nat.lt_irrefl 0 hn).elim
  · apply power_reflect em (n := n) (pos_one F).le
    rw [roots_pow, power_one]
    rw [minus_zero] at h
    exact h.le

theorem root_lower_test (k : 1 < x) (e : Eventual (fun n => x ≤ roots em C a n)) :
    ¬ a ⟶ᵣ 0 := by
  intro t
  obtain ⟨_, l, r⟩ := (e.and (roots_of_null em C t)).witness
  exact not_lt_of_ge (le_trans l r) k

def TestResult (a : RealSeq F) (x : El F) :=
  0 ≤ x ∧ (x < 1 → Absolute a) ∧ (1 < x → ¬ a ⟶ᵣ 0 ∧ Diverges a)

theorem root_test (t : roots em C a ⟶ᵣ x) : TestResult a x := by
  have p : 0 ≤ x := limit_order em (tends_constant 0) t (Eventual.all (roots_nn em C a))
  refine ⟨p, fun k => ?_, fun k => ?_⟩
  · obtain ⟨q, hq, lq⟩ := between_el k
    exact root_upper_test em C (lt_of_le_of_lt p hq) lq ((t.below hq).mono fun _ e => e.le)
  · obtain ⟨q, hq, lq⟩ := between_el k
    have d := root_lower_test em C hq ((t.above lq).mono fun _ e => e.le)
    exact ⟨d, divergence d⟩

/-- Se exige acotación de las raíces, sin introducir infinitos en el cuerpo. -/
theorem limsup_test (h : Bounded (roots em C a)) : TestResult a (limSup em C h) := by
  have t := tends_upper em C h
  have p : 0 ≤ limSup em C h := limit_order em (tends_constant 0) t (Eventual.all fun n =>
    le_trans (roots_nn em C a n) (le_upper C h.1 le_rfl))
  refine ⟨p, fun k => ?_, fun k => ?_⟩
  · obtain ⟨q, hq, lq⟩ := between_el k
    apply root_upper_test em C (lt_of_le_of_lt p hq) lq
    exact (t.below hq).mono fun _ e => le_trans (le_upper C h.1 le_rfl) e.le
  · have d : ¬ a ⟶ᵣ 0 := by
      intro z
      obtain ⟨N, hN⟩ := roots_of_null em C z
      obtain ⟨M, hM⟩ := t.above k
      exact not_lt_of_ge (upper_le C h.1 (N := N+M) (fun n hn => hN n (by omega)))
        (hM _ (by omega))
    exact ⟨d, divergence d⟩

end

end TratadoAnalisis.Chapter14
