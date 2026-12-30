import TratadoAnalisis.Chapter24.Radius
import TratadoAnalisis.Chapter14.RootTest

/-! §24.4. Cauchy–Hadamard. Se distinguen las raíces no acotadas, el límite
superior nulo y el límite superior estrictamente positivo. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B : RealSeq F} {c r x y t L : El F}

theorem tail_above (em : ∀ p : Prop, p ∨ ¬p) (h : ¬ UpperBounded A) (t : El F) (N : Nat) :
    ∃ n ≥ max N 1, t < A n := by
  apply recover_prop em
  intro k
  obtain ⟨b,_,p⟩ := prefix_bound A (max N 1)
  have ex : ∃ d, t ≤ d ∧ b ≤ d := by
    rcases comparable t b with z | z
    · exact ⟨b,z,le_rfl⟩
    · exact ⟨t,le_rfl,z⟩
  obtain ⟨d,v,w⟩ := ex
  refine h ⟨d,fun n => ?_⟩
  rcases Nat.lt_or_ge n (max N 1) with s | s
  · exact le_trans (sides _).2 (le_trans (p n s) w)
  exact le_trans (le_of_no_lt em (fun z => k ⟨n,s,z⟩)) v

theorem finite_radius_of_threshold (hr : 0 < r)
    (inside : ∀ x, mag x < r → Summable (fun n => A n * powers x n))
    (outside : ∀ x, Summable (fun n => A n * powers x n) → mag x ≤ r) :
    FiniteRadius A r := by
  refine ⟨outside,fun t ht => ?_⟩
  have ex : ∃ y, 0 ≤ y ∧ t ≤ y ∧ y < r := by
    rcases comparable t 0 with h | h
    · exact ⟨0,le_rfl,h,hr⟩
    · exact ⟨t,h,le_rfl,ht⟩
  obtain ⟨y,hy,ty,yr⟩ := ex
  obtain ⟨z,l,k⟩ := between_el yr
  have e := mag_of_nonneg (le_trans hy l.le)
  exact ⟨z,e.symm ▸ lt_of_le_of_lt ty l,inside z (by rwa [e])⟩

theorem center_offset (A : RealSeq F) : Summable (fun n => A n * powers 0 n) := by
  have h : Summable (fun n => A n * powers (0-0) n) := center_converges A 0
  rwa [sub_same] at h

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

theorem root_evaluation (A : RealSeq F) (x : El F) (n : Nat) :
    roots em C (fun i => A i * powers x i) n = roots em C A n * mag x := by
  cases n with
  | zero => exact (zero_times _).symm
  | succ n =>
    have e : powers (roots em C (fun i => A i * powers x i) (n+1)) (n+1) =
        powers (roots em C A (n+1) * mag x) (n+1) := by
      rw [roots_pow,power_mul,roots_pow,mag_mul,power_mag]
    exact le_antisymm
      (power_reflect em (n := n) (product_nn (roots_nn em C A _) (mag_pos x)) (le_of_eq e))
      (power_reflect em (n := n) (roots_nn em C _ _) (le_of_eq e.symm))

theorem term_root (A : RealSeq F) (c x : El F) (n : Nat) :
    roots em C (term A c x) n = mag (x-c) * roots em C A n := by
  rw [times_comm]
  exact root_evaluation em C A _ _

theorem evaluated_magnitude (A : RealSeq F) (c x : El F) (n : Nat) :
    mag (term A c x (n+1)) = powers (mag (x-c) * roots em C A (n+1)) (n+1) := by
  rw [← term_root,roots_pow]

theorem roots_unbounded_radius (h : ¬ UpperBounded (roots em C A)) : FiniteRadius A 0 := by
  refine ⟨fun x hx => le_of_no_lt em ?_,fun t ht =>
    ⟨0,lt_of_lt_of_le ht (mag_pos _),center_offset A⟩⟩
  intro pos
  obtain ⟨N,k⟩ := roots_of_null em C (terms_zero hx)
  obtain ⟨n,hn,t⟩ := tail_above em h (recip (mag x) (ne_of_gt pos)) N
  have z := (scale_lt _ _ pos).mpr t
  rw [inv_times,← root_evaluation] at z
  exact not_lt_of_ge (k n (le_trans (Nat.le_max_left _ _) hn)) z

theorem hadamard_inside (h : Bounded (roots em C A)) (k : limSup em C h * mag x < 1) :
    Absolute (fun n => A n * powers x n) := by
  have nn := product_nn (limsup_test em C h).1 (mag_pos x)
  obtain ⟨q,p,t⟩ := between_el k
  have z := (tends_upper em C h).mul (tends_constant (mag x))
  apply root_upper_test em C (lt_of_le_of_lt nn p) t
  apply (z.below p).mono
  intro n hn
  rw [root_evaluation]
  exact le_trans (mul_le_el (le_upper C h.1 le_rfl) (mag_pos x)) hn.le

theorem hadamard_outside (h : Bounded (roots em C A)) (k : 1 < limSup em C h * mag x) :
    ¬ (fun n => A n * powers x n) ⟶ᵣ 0 := by
  intro t
  have pos : 0 < mag x := by
    apply lt_of_le_of_ne (mag_pos x)
    intro e
    rw [← e,times_zero] at k
    exact not_lt_of_ge (pos_one F).le k
  obtain ⟨N,u⟩ := roots_of_null em C t
  obtain ⟨M,v⟩ := ((tends_upper em C h).mul (tends_constant (mag x))).above k
  have y : upper C h.1 (N+M) ≤ recip (mag x) (ne_of_gt pos) := by
    apply upper_le C h.1
    intro n hn
    apply (Chapter12.scale _ _ pos).mp
    rw [inv_times,← root_evaluation]
    exact u n (by omega)
  have z := mul_le_el y pos.le
  rw [inv_times] at z
  exact not_lt_of_ge z (v (N+M) (by omega))

theorem hadamard_zero (h : Bounded (roots em C A)) (k : limSup em C h = 0) :
    InfiniteRadius A := by
  intro t
  refine ⟨t+1,lt_of_lt_of_le (lt_plus t (pos_one F)) (sides _).2,
    absolute_summable em C (hadamard_inside em C h ?_)⟩
  rw [k,zero_times]
  exact pos_one F

theorem hadamard_positive (h : Bounded (roots em C A)) (k : 0 < limSup em C h) :
    FiniteRadius A (recip _ (ne_of_gt k)) := by
  apply finite_radius_of_threshold (recip_pos k)
  · intro x hx
    apply absolute_summable em C
    apply hadamard_inside em C h
    have z := (scale_lt _ _ k).mpr hx
    rwa [inv_times,times_comm] at z
  · intro x hx
    apply le_of_no_lt em
    intro gt
    have z := (scale_lt _ _ k).mpr gt
    rw [inv_times,times_comm] at z
    exact hadamard_outside em C h z (terms_zero hx)

theorem cauchy_hadamard (A : RealSeq F) :
    (¬ UpperBounded (roots em C A) ∧ FiniteRadius A 0) ∨
    ∃ h : Bounded (roots em C A),
      (limSup em C h = 0 ∧ InfiniteRadius A) ∨
      ∃ k : 0 < limSup em C h, FiniteRadius A (recip _ (ne_of_gt k)) := by
  rcases em (UpperBounded (roots em C A)) with t | t
  · have h : Bounded (roots em C A) := ⟨t,0,roots_nn em C A⟩
    refine Or.inr ⟨h,?_⟩
    rcases em (limSup em C h = 0) with k | k
    · exact Or.inl ⟨k,hadamard_zero em C h k⟩
    have p := lt_of_le_of_ne (limsup_test em C h).1 (Ne.symm k)
    exact Or.inr ⟨p,hadamard_positive em C h p⟩
  · exact Or.inl ⟨t,roots_unbounded_radius em C t⟩

include em C in
theorem unchanged_tail (h : Eventual (fun n => A n = B n)) : Summable A → Summable B := by
  intro k
  apply (series_cauchy em C).mpr
  intro ε e
  obtain ⟨N,p⟩ := h
  obtain ⟨M,t⟩ := small_blocks k ε e
  refine ⟨N+M,fun n m hn w => ?_⟩
  have eq : block A n m = block B n m :=
    le_antisymm (blocks_le w.le (fun i hi _ => le_of_eq (p i (by omega))))
      (blocks_le w.le (fun i hi _ => le_of_eq (p i (by omega)).symm))
  rw [← eq]
  exact t n m (by omega) w

include em C in
theorem same_radii (h : Eventual (fun n => A n = B n)) :
    (FiniteRadius A r ↔ FiniteRadius B r) ∧ (InfiniteRadius A ↔ InfiniteRadius B) := by
  have same (x : El F) : Summable (fun n => A n * powers x n) ↔
      Summable (fun n => B n * powers x n) :=
    ⟨unchanged_tail em C (h.mono (fun n e => congrArg (fun z => z * powers x n) e)),
     unchanged_tail em C (h.mono (fun n e => congrArg (fun z => z * powers x n) e.symm))⟩
  have w (x : El F) : InteriorRadius A x ↔ InteriorRadius B x :=
    exists_congr fun y => and_congr_right fun _ => same y
  simp only [FiniteRadius,InfiniteRadius,w,same,and_self]

theorem same_distances (A : RealSeq F) (c t : El F) : distances A c = distances A t := by
  have sub (a b : El F) : distances A a ⊆ distances A b := by
    rintro _ ⟨z,hz,rfl⟩
    have k : z-a+b-b = z-a := by
      change z-a+b+ -b = z-a
      rw [plus_assoc,plus_neg,plus_zero]
    refine ⟨z-a+b,?_,congrArg mag k⟩
    change Summable (fun i => A i * powers (z-a+b-b) i)
    rw [k]
    exact hz
  exact Set.Subset.antisymm (sub c t) (sub t c)

end

end TratadoAnalisis.Chapter24
