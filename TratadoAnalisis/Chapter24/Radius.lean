import TratadoAnalisis.Chapter24.Core

/-! §§24.1–2. Mayoración geométrica y clasificación por las distancias admitidas. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable {A : RealSeq F} {r t : El F}

theorem evaluated_bound (hs : Summable (fun n => A n * powers t n)) :
    ∃ M, 0 ≤ M ∧ ∀ n, mag (A n * powers t n) ≤ M :=
  bounded_iff.mp (terms_zero hs).bounded

theorem radius_majorant (hr : 0 ≤ r) (h : InteriorRadius A r) :
    ∃ M q, 0 ≤ M ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x, mag x ≤ r → ∀ n,
      mag (A n * powers x n) ≤ M * powers q n := by
  obtain ⟨y,hy,hs⟩ := h
  obtain ⟨M,hm,hb⟩ := evaluated_bound hs
  have pos := lt_of_le_of_lt hr hy
  let q := r * recip (mag y) (ne_of_gt pos)
  have eq : q * mag y = r := div_cancel _ _
  have hq := product_nn hr (recip_pos pos).le
  refine ⟨M,q,hm,hq,(scale_lt _ _ pos).mp ?_,?_⟩
  · rw [eq,one_times]
    exact hy
  intro z hz n
  apply le_trans _ (mul_le_el (hb n) (power_nn hq n))
  rw [mag_mul, mag_mul, power_mag, power_mag, times_assoc,
    ← power_mul,times_comm (mag y),eq]
  exact mul_left (power_le (mag_pos z) hz n) (mag_pos _)

theorem finite_radius_iff (em : ∀ p : Prop, p ∨ ¬p) : FiniteRadius A r ↔
    (∀ d ∈ distances A c, d ≤ r) ∧ (∀ b, (∀ d ∈ distances A c, d ≤ b) → r ≤ b) := by
  have eq : ∀ x : El F, x+c-c = x := fun x => by
    change x+c+ -c = x
    rw [plus_assoc,plus_neg,plus_zero]
  have aux : ∀ x : El F, Summable (fun n => A n * powers x n) → mag x ∈ distances A c := by
    intro z hz
    refine ⟨z+c,?_,congrArg mag (eq z)⟩
    change Summable (fun n => A n * powers (z+c-c) n)
    rw [eq]
    exact hz
  constructor
  · rintro ⟨h,k⟩
    refine ⟨?_,fun b hb => le_of_no_lt em ?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact h _ hz
    · intro lt
      obtain ⟨z,l,hz⟩ := k b lt
      exact (not_lt_of_ge (hb _ (aux z hz))) l
  · rintro ⟨h,k⟩
    refine ⟨fun z hz => h _ (aux z hz),?_⟩
    intro b lt
    apply recover_prop em
    intro no
    apply (not_lt_of_ge (k b ?_)) lt
    rintro _ ⟨z,hz,rfl⟩
    exact le_of_no_lt em fun u => no ⟨z-c,u,hz⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
include em C

theorem interior_absolute (h : InteriorRadius A (mag x)) :
    Absolute (fun n => A n * powers x n) := by
  obtain ⟨M,q,_,hq,k,t⟩ := radius_majorant (mag_pos x) h
  have g : Summable (powers q) := (geometric_iff em C).mpr ((mag_of_nonneg hq).symm ▸ k)
  obtain ⟨s,_⟩ := direct_comparison em C (magnitudes_nn (fun n => A n * powers x n))
    (t x le_rfl) (scale_series g M)
  exact s

theorem radius_classification (A : RealSeq F) :
    (∃ r, FiniteRadius A r) ∨ InfiniteRadius A := by
  rcases em (∃ b, ∀ d ∈ distances A (0 : El F), d ≤ b) with h|h
  · obtain ⟨b,hb⟩ := h
    obtain ⟨r,t⟩ := exists_sup C (show mag (0-0 : El F) ∈ distances A 0 from
      ⟨0,center_converges A 0,rfl⟩) hb
    exact Or.inl ⟨r,(finite_radius_iff em (c := 0)).mpr t⟩
  · refine Or.inr fun t => recover_prop em fun k => h ⟨t,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact le_of_no_lt em fun u => k ⟨_,u,hz⟩

omit em C in
theorem FiniteRadius.exclusive (h : FiniteRadius A r) : ¬ InfiniteRadius A := by
  intro k
  obtain ⟨z,hz,t⟩ := k r
  exact (not_lt_of_ge (h.1 _ t)) hz

theorem radius_domain (h : FiniteRadius A r) :
    x ∈ convergence A c ↔ mag (x-c) < r ∨
      (mag (x-c) = r ∧ Summable (term A c x)) := by
  constructor
  · intro k
    rcases split_lt em (mag (x-c)) r with lt|ge
    · exact Or.inl lt
    · exact Or.inr ⟨le_antisymm (h.1 _ k) ge,k⟩
  · rintro (k|k)
    · exact absolute_summable em C (interior_absolute em C (h.2 _ k))
    · exact k.2

theorem smaller_distance (h : r ∈ distances A c) (ht : 0 ≤ t) (k : t < r) :
    t ∈ distances A c := by
  obtain ⟨z,hz,rfl⟩ := h
  have e : mag (t+c-c) = t := by
    change mag (t+c+ -c) = t
    rw [plus_assoc,plus_neg,plus_zero,mag_of_nonneg ht]
  exact ⟨t+c,absolute_summable em C (interior_absolute em C (x := t+c-c)
    ⟨z-c,lt_of_eq_of_lt e k,hz⟩),e⟩

end

end TratadoAnalisis.Chapter24
