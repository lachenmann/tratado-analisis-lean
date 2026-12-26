import TratadoAnalisis.Chapter14.Blocks

/-! §§14.4–14.6. Series no negativas y comparación directa o por cocientes. -/

namespace TratadoAnalisis.Chapter14

universe u

open Chapter12 Chapter13

noncomputable section

variable {F : OrderedFieldData.{u}} {a b c : RealSeq F} {x y z : El F}

def Nonneg (a : RealSeq F) := ∀ n, 0 ≤ a n

theorem rising_sums (h : Nonneg a) : Rising (sums a) :=
  rising_steps fun n => add_bound _ (h (n+1))

theorem sums_nn (h : Nonneg a) (n : Nat) : 0 ≤ sums a n :=
  le_trans (h 0) (rising_sums h (Nat.zero_le n))

theorem block_nn (h : Nonneg a) {i j : Nat} (k : i ≤ j) : 0 ≤ block a i j :=
  (sub_nonneg_iff _ _).mpr (rising_sums h k)

theorem scale_sums (h : SumsTo a x) (y : El F) : SumsTo (constant y * a) (y*x) := by
  rw [SumsTo, sums_scale]
  exact Tends.const_mul h y

theorem scale_series (h : Summable a) (x : El F) : Summable (constant x * a) := by
  obtain ⟨y, t⟩ := h
  exact ⟨_, scale_sums t x⟩

theorem scale_iff (h : x ≠ 0) : Summable (constant x * a) ↔ Summable a := by
  refine ⟨fun k => ?_, fun k => scale_series k _⟩
  have eq : constant (recip x h) * (constant x * a) = a := by
    funext n
    change recip x h * (x * a n) = _
    rw [← times_assoc, inv_times, one_times]
  exact eq ▸ scale_series k (recip x h)

theorem add_series (ha : Summable a) (hb : Summable b) : Summable (a+b) := by
  obtain ⟨x, t⟩ := ha
  obtain ⟨y, k⟩ := hb
  rw [Summable, sums_add]
  exact ⟨_, t.add k⟩

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem nonneg_sum (h : Nonneg a) (hu : UpperBounded (sums a)) :
    SumsTo a (upper C hu 0) := rising_limit em C (rising_sums h) hu

include em C in
theorem nonneg_iff (h : Nonneg a) : Summable a ↔ UpperBounded (sums a) :=
  ⟨fun ⟨_, t⟩ => t.bounded.1, fun k => ⟨_, nonneg_sum em C h k⟩⟩

include em C in
theorem compare_eventual (h : Nonneg a) (k : Eventual (fun n => a n ≤ b n))
    (hb : Summable b) : Summable a := by
  apply (series_cauchy em C).mpr
  intro ε e
  obtain ⟨N, t⟩ := small_blocks hb ε e
  obtain ⟨M, l⟩ := k
  refine ⟨N+M, fun n m hn hm => ?_⟩
  rw [mag_of_nonneg (block_nn h hm.le)]
  exact lt_of_le_of_lt (blocks_le hm.le (fun i hi _ => l i (by omega)))
    (lt_of_le_of_lt (sides _).2 (t n m (by omega) hm))

include em C in
theorem direct_comparison (h : Nonneg a) (k : ∀ n, a n ≤ b n) (hb : Summable b) :
    ∃ ha : Summable a, 0 ≤ total em ha ∧ total em ha ≤ total em hb := by
  have ha := compare_eventual em C h (Eventual.all k) hb
  exact ⟨ha, limit_order em (tends_constant 0) (tends_limit em ha) (Eventual.all (sums_nn h)),
    limit_order em (tends_limit em ha) (tends_limit em hb)
      (Eventual.all fun _ => sums_le fun n _ => k n)⟩

include em C in
theorem compare_divergence (h : Nonneg a) (k : Eventual (fun n => a n ≤ b n))
    (ha : Diverges a) : Diverges b := fun hb => ha (compare_eventual em C h k hb)

/- El valor del cociente en un cero del denominador se fija por separado. -/
include em in
theorem quotient_rule (x y : El F) :
    ∃! v, v ∈ F.S ∧ ((y = 0 ∧ v = F.z) ∨ (∃ h : y ≠ 0, v = (x * recip y h).val)) := by
  rcases em (y = 0) with e | e
  · exact ⟨_, ⟨(0 : El F).mem, Or.inl ⟨e, rfl⟩⟩,
      fun _ t => (t.2.resolve_right (fun ⟨k,_⟩ => k e)).2⟩
  · exact ⟨_, ⟨(x * recip y e).mem, Or.inr ⟨e, rfl⟩⟩, fun _ t => by
      obtain ⟨_, r⟩ := t.2.resolve_left fun k => e k.1
      exact r⟩

def quo (x y : El F) := out F _ (quotient_rule em x y)
def quotient (a b : RealSeq F) : RealSeq F := fun n => quo em (a n) (b n)

theorem quo_zero (x : El F) : quo em x 0 = 0 :=
  El.ext (((output_spec (quotient_rule em x 0)).2.resolve_right fun ⟨k,_⟩ => k rfl).2)

theorem quo_value (x : El F) (h : y ≠ 0) : quo em x y = x * recip y h := by
  obtain ⟨_, e⟩ := (output_spec (quotient_rule em x y)).2.resolve_left fun k => h k.1
  exact El.ext e

theorem quo_cancel (x : El F) (h : y ≠ 0) : quo em x y * y = x := by
  rw [quo_value em x h, div_cancel]

theorem quotient_bounds (p : Eventual (fun n => 0 < b n)) (l : 0 < x)
    (t : quotient em a b ⟶ᵣ x) :
    Eventual (fun n => half x * b n ≤ a n ∧ a n ≤ (x + half x) * b n) := by
  apply (p.and ((t.above (half_lt l)).and (t.below (lt_plus _ (half_pos l))))).mono
  intro n k
  have u := mul_le_el k.2.1.le k.1.le
  have v := mul_le_el k.2.2.le k.1.le
  unfold quotient at u v
  rw [quo_cancel em _ (ne_of_gt k.1)] at u v
  exact ⟨u, v⟩

include C in
theorem limit_comparison (ha : Nonneg a) (hb : Nonneg b)
    (p : Eventual (fun n => 0 < b n)) (l : 0 < x) (t : quotient em a b ⟶ᵣ x) :
    Summable a ↔ Summable b := by
  have bounds := quotient_bounds em p l t
  constructor
  · intro h
    apply (scale_iff (ne_of_gt (half_pos l))).mp
    exact compare_eventual em C (fun n => product_nn (half_pos l).le (hb n))
      (bounds.mono fun _ k => k.1) h
  · exact fun h => compare_eventual em C ha (bounds.mono fun _ k => k.2)
      (scale_series h (x + half x))

include C in
theorem zero_comparison (ha : Nonneg a) (p : Eventual (fun n => 0 < b n))
    (t : quotient em a b ⟶ᵣ 0) (h : Summable b) : Summable a := by
  apply compare_eventual em C ha _ h
  apply (p.and (t.below (pos_one F))).mono
  intro n k
  have m := mul_le_el k.2.le k.1.le
  unfold quotient at m
  rwa [quo_cancel em _ (ne_of_gt k.1), one_times] at m

end

end TratadoAnalisis.Chapter14
