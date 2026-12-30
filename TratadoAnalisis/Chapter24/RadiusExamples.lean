import TratadoAnalisis.Chapter24.Hadamard
import TratadoAnalisis.Chapter16.Numerals

/-! §§24.2.6 y 24.4. Ejemplos de radios y raíces. -/

namespace TratadoAnalisis.Chapter24

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter23

noncomputable section

variable {F : OrderedFieldData.{u}} {A B : RealSeq F} {c r x y t L : El F}

theorem roots_powers (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
    (u : RealSeq F) (p : Nonneg u) (n : Nat) :
    roots em C (fun i => powers (u i) i) (n+1) = u (n+1) := by
  have e : powers (roots em C (fun i => powers (u i) i) (n+1)) (n+1) =
      powers (u (n+1)) (n+1) := by
    rw [roots_pow,mag_of_nonneg (power_nn (p _) _)]
  exact le_antisymm (power_reflect em (n := n) (p _) (le_of_eq e))
    (power_reflect em (n := n) (roots_nn em C _ _) (le_of_eq e.symm))

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem zero_radius_example :
    FiniteRadius (fun n => powers (num F n) n) 0 := by
  apply roots_unbounded_radius em C
  rintro ⟨b,hb⟩
  obtain ⟨⟨_,n,rfl⟩,h⟩ := numerals_unbounded em C b
  have z := hb (n+1)
  rw [roots_powers em C (num F) (num_nn F)] at z
  exact not_lt_of_ge (le_trans ((num_le F n (n+1)).mp (Nat.le_succ _)) z) h

include em C in
theorem infinite_radius_example : InfiniteRadius (powers (0 : El F)) := by
  intro t
  refine ⟨t+1,lt_of_lt_of_le (lt_plus t (pos_one F)) (sides _).2,?_⟩
  simp only [← power_mul,zero_times]
  exact (geometric_iff em C).mpr (by rw [mag_zero]; exact pos_one F)

include em C in
theorem scaled_geometric (hr : 0 < r) (x : El F) :
    Summable (fun n => powers (recip r (ne_of_gt hr)) n * powers x n) ↔ mag x < r := by
  simp only [← power_mul]
  rw [geometric_iff em C,mag_mul,mag_of_nonneg (recip_pos hr).le,times_comm,
    ← scale_lt _ _ hr,div_cancel,one_times]

include em C in
theorem prescribed_example (hr : 0 < r) : FiniteRadius (powers (recip r (ne_of_gt hr))) r :=
  finite_radius_of_threshold hr (fun x => (scaled_geometric em C hr x).mpr)
    (fun x h => ((scaled_geometric em C hr x).mp h).le)

def oscillatingBase (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if n%2 = 0 then 1+1 else halfUnit F

def oscillating (F : OrderedFieldData.{u}) : RealSeq F :=
  fun n => if n = 0 then 0 else powers (oscillatingBase F n) n

theorem oscillating_roots (n : Nat) :
    roots em C (oscillating F) (n+1) = oscillatingBase F (n+1) := by
  have p : Nonneg (oscillatingBase F) := by
    intro i
    unfold oscillatingBase
    split
    · exact (two_pos F).le
    · exact (halfUnit_pos F).le
  have e : powers (roots em C (oscillating F) (n+1)) (n+1) =
      powers (oscillatingBase F (n+1)) (n+1) := by
    rw [roots_pow,oscillating,if_neg (Nat.succ_ne_zero _),mag_of_nonneg (power_nn (p _) _)]
  exact le_antisymm (power_reflect em (n := n) (p _) (le_of_eq e))
    (power_reflect em (n := n) (roots_nn em C _ _) (le_of_eq e.symm))

theorem oscillating_even (k : Nat) : roots em C (oscillating F) (2*k+1+1) = 1+1 := by
  rw [oscillating_roots,oscillatingBase,if_pos (by omega)]

theorem oscillating_odd (k : Nat) : roots em C (oscillating F) (2*k+1) = halfUnit F := by
  rw [oscillating_roots,oscillatingBase,if_neg (by omega)]

theorem half_below_two (F : OrderedFieldData.{u}) : halfUnit F < 1+1 := by
  have h := lt_plus (halfUnit F) (halfUnit_pos F)
  rw [unit_split] at h
  exact lt_trans h (lt_plus _ (pos_one F))

theorem oscillating_not_convergent : ¬ Converges (roots em C (oscillating F)) := by
  rintro ⟨x,hx⟩
  have a := reindex (f := fun k => 2*k+1) hx (fun k => by omega)
  have b := reindex (f := fun k => 2*k+1+1) hx (fun k => by omega)
  have h : constant (halfUnit F) ⟶ᵣ x :=
    a.congr (Eventual.all fun k => oscillating_odd em C k)
  have t : constant (1+1 : El F) ⟶ᵣ x :=
    b.congr (Eventual.all fun k => oscillating_even em C k)
  exact (ne_of_lt (half_below_two F)) ((limit_unique em (tends_constant _) h).trans
    (limit_unique em t (tends_constant _)))

theorem oscillating_sup : ∃ h : Bounded (roots em C (oscillating F)),
    limSup em C h = 1+1 := by
  have p : ∀ n, roots em C (oscillating F) n ≤ 1+1 := by
    rintro (_ | n)
    · exact (two_pos F).le
    rw [oscillating_roots,oscillatingBase]
    split
    · exact le_rfl
    · exact (half_below_two F).le
  have h : Bounded (roots em C (oscillating F)) :=
    ⟨⟨1+1,p⟩,0,roots_nn em C _⟩
  refine ⟨h,limit_unique em (tends_upper em C h) ?_⟩
  apply (tends_constant _).congr
  apply Eventual.all
  intro N
  apply le_antisymm
  · exact le_trans (le_of_eq (oscillating_even em C N).symm)
      (le_upper C h.1 (by omega))
  · exact upper_le C h.1 (fun n _ => p n)

include em C in
theorem oscillating_radius : FiniteRadius (oscillating F) (halfUnit F) := by
  obtain ⟨h,e⟩ := oscillating_sup em C
  have k : ∀ d, limSup em C h = d → ∀ hd : 0 < d,
      FiniteRadius (oscillating F) (recip d (ne_of_gt hd)) := by
    rintro _ rfl hd
    exact hadamard_positive em C h hd
  exact k _ e (two_pos F)

end

end TratadoAnalisis.Chapter24
