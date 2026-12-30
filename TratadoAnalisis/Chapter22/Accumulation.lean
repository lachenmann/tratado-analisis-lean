import TratadoAnalisis.Chapter22.Newton
import TratadoAnalisis.Chapter20.Lipschitz
import TratadoAnalisis.Chapter21.Continuity

/-! §22.1. Acumulada, incrementos exactos y cota de Lipschitz. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) {f : RFun D}
variable (h : Integrable f a b) {p q : Point (closedSegment a b)}

include h

def accum (h : Integrable f a b) : RFun (closedSegment a b) :=
  fun p => integral em (h.subsegment em C le_rfl p.property.1 p.property.2)

theorem accum_spec (p : Point (closedSegment a b)) :
    HasIntegral f a p.val (accum em C h p) := integral_spec em _

theorem accum_endpoints (hab : a ≤ b) :
    accum em C h (lo hab) = 0 ∧ accum em C h (hi hab) = integral em h :=
  ⟨(accum_spec em C h _).unique em
    (integral_singleton _ ((integral_spec em h).domain (lo hab).property)),
   (accum_spec em C h _).unique em (integral_spec em h)⟩

theorem accum_increment (k : p.val ≤ q.val) :
    HasIntegral f p.val q.val (accum em C h q - accum em C h p) := by
  have i := integral_spec em (h.subsegment em C p.property.1 k q.property.2)
  have e := (accum_spec em C h q).unique em ((accum_spec em C h p).join i)
  rw [e,plus_comm]
  have eq : ∀ x y : El F, x+y-y = x := fun x y => by
    change x+y+ -y = x
    rw [plus_assoc,plus_neg,plus_zero]
  rw [eq]
  exact i

theorem accum_bounds (k : p.val ≤ q.val) (t : Controls f p.val q.val L M) :
    L*(q.val-p.val) ≤ accum em C h q - accum em C h p ∧
    accum em C h q - accum em C h p ≤ M*(q.val-p.val) :=
  (accum_increment em C h k).bounds em t

theorem accum_mean (k : p.val < q.val) (t : Controls f p.val q.val L M)
    (e : (q.val-p.val)*x = accum em C h q - accum em C h p) : L ≤ x ∧ x ≤ M := by
  have s := (sub_pos_iff _ _).mpr k
  have u := accum_bounds em C h k.le t
  rw [← e,times_comm _ x] at u
  exact ⟨(scale _ _ s).mp u.1,(scale _ _ s).mp u.2⟩

theorem accum_lipschitz_bound (t : Controls f a b (-L) L)
    (q p : Point (closedSegment a b)) :
    mag (accum em C h q - accum em C h p) ≤ L * mag (q.val - p.val) := by
  have aux : ∀ u v : Point (closedSegment a b), u.val ≤ v.val →
      mag (accum em C h v - accum em C h u) ≤ L * mag (v.val - u.val) := by
    intro u v k
    have s := accum_bounds em C h k (t.sub u.property.1 v.property.2)
    rw [neg_times] at s
    rw [mag_of_nonneg ((sub_nonneg_iff _ _).mpr k)]
    exact (mag_le _ _).mpr s
  rcases split_lt em p.val q.val with k|k
  · exact aux p q k.le
  · rw [dist_symm,dist_symm q.val]
    exact aux q p k

theorem accum_lipschitz : Lipschitz (accum em C h) := by
  obtain ⟨m,n,t⟩ := (integral_spec em h).bounded
  let K := mag m + mag n
  have l : mag m ≤ K := by
    simpa only [plus_zero] using add_le_add_el (le_refl (mag m)) (mag_pos n)
  have r : mag n ≤ K := by
    simpa only [zero_plus] using add_le_add_el (mag_pos m) (le_refl (mag n))
  refine ⟨K,le_trans (mag_pos _) l,accum_lipschitz_bound em C h ?_⟩
  intro z hz
  have v := t z hz
  exact ⟨le_trans ((mag_le _ _).mp l).1 v.1,le_trans v.2 ((mag_le _ _).mp r).2⟩

theorem accum_uniform : Uniform (accum em C h) := by
  obtain ⟨_,k⟩ := accum_lipschitz em C h
  exact k.uniform

end

end TratadoAnalisis.Chapter22
