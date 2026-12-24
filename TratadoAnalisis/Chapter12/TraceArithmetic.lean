import TratadoAnalisis.Chapter12.Transport

/-! §§12.6.3–7. Se interpolan dos racionales consecutivamente. Así basta
la densidad y no hace falta elegir simultáneamente aproximantes. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions

noncomputable section
variable {E F : OrderedFieldData.{u}}

private theorem refine_sum (d : Dense E) {a x y : El E} (h : a < x + y) :
    ∃ r : Q.{u}, j E r < x ∧ a < j E r + y := by
  have k : a - y < x := (translate_lt _ _ y).mp (by rw [minus_plus]; exact h)
  obtain ⟨r, hr, kr⟩ := d _ _ k
  have e := (translate_lt _ _ y).mpr hr
  rw [minus_plus] at e
  exact ⟨r, kr, e⟩

theorem trace_sum (d : Dense E) (q : Q.{u}) (x y : El E) :
    q.val ∈ lowerTrace (x + y) ↔ ∃ r s : Q.{u},
      r.val ∈ lowerTrace x ∧ s.val ∈ lowerTrace y ∧ q < r + s := by
  rw [mem_trace]
  constructor
  · intro h
    obtain ⟨r, hr, kr⟩ := refine_sum d h
    rw [plus_comm (j E r)] at kr
    obtain ⟨s, hs, ks⟩ := refine_sum d kr
    refine ⟨r, s, (mem_trace r x).mpr hr, (mem_trace s y).mpr hs, (j_lt E _ _).mpr ?_⟩
    rw [j_add, plus_comm]
    exact ks
  · rintro ⟨r, s, hr, hs, hq⟩
    have h := (j_lt E _ _).mp hq
    rw [j_add] at h
    have k := (translate_lt _ _ (j E s)).mpr ((mem_trace r x).mp hr)
    have l := (translate_lt _ _ x).mpr ((mem_trace s y).mp hs)
    rw [plus_comm _ x, plus_comm y x] at l
    exact lt_trans h (lt_trans k l)

theorem j_pos (E : OrderedFieldData.{u}) (q : Q.{u}) : 0 < q ↔ 0 < j E q := by
  rw [j_lt E 0 q, j_zero]

theorem j_neg_iff (E : OrderedFieldData.{u}) (q : Q.{u}) : q < 0 ↔ j E q < 0 := by
  rw [j_lt E q 0, j_zero]

private theorem refine_product (d : Dense E) {a x y : El E} (ha : 0 ≤ a)
    (hy : 0 < y) (h : a < x * y) : ∃ r : Q.{u}, 0 < r ∧ j E r < x ∧ a < j E r * y := by
  let b := a * recip y (ne_of_gt hy)
  have e : b * y = a := div_cancel _ _
  have k : b < x := (scale_lt b x hy).mp (by rw [e]; exact h)
  have p : 0 ≤ b := (scale 0 b hy).mp (by rw [e, times_comm 0, times_zero]; exact ha)
  obtain ⟨r, hr, kr⟩ := d _ _ k
  have h' := (scale_lt _ _ hy).mpr hr
  rw [e] at h'
  exact ⟨r, (j_pos E r).mpr (lt_of_le_of_lt p hr), kr, h'⟩

theorem trace_product (d : Dense E) (q : Q.{u}) {x y : El E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    q.val ∈ lowerTrace (x * y) ↔ q < 0 ∨ ∃ r s : Q.{u},
      0 < r ∧ 0 < s ∧ r.val ∈ lowerTrace x ∧ s.val ∈ lowerTrace y ∧ q < r * s := by
  rw [mem_trace]
  constructor
  · intro h
    rcases Rationals.Trichotomy.TA_PRO_00172_rational_trichotomy q.mem
      (0 : Q.{u}).mem with hq | hq
    · exact Or.inl hq
    · have hn : 0 ≤ j E q := by
        rw [← j_zero E, ← j_le]
        rcases hq with eq | lt
        · exact le_of_eq (El.ext eq.symm)
        exact lt.1
      have pos := lt_of_le_of_lt hn h
      have py : 0 < y := lt_of_le_of_ne hy (by
        intro eq
        rw [← eq, times_zero] at pos
        exact (lt_irrefl _ pos))
      obtain ⟨r, pr, hr, kr⟩ := refine_product d hn py h
      rw [times_comm] at kr
      obtain ⟨s, ps, hs, ks⟩ := refine_product d hn ((j_pos E _).mp pr) kr
      refine Or.inr ⟨r, s, pr, ps, (mem_trace r x).mpr hr, (mem_trace s y).mpr hs, (j_lt E _ _).mpr ?_⟩
      rw [j_mul, times_comm]
      exact ks
  · rintro (h | ⟨r, s, pr, ps, hr, hs, k⟩)
    · have p : (0 : El E) ≤ x * y :=
        E.laws.2.2.2 _ _ _ x.mem y.mem hx hy (times_spec x y)
      exact lt_of_lt_of_le ((j_neg_iff E q).mp h) p
    · have pr' := (j_pos E r).mp pr
      have ps' := (j_pos E s).mp ps
      have h := (j_lt E _ _).mp k
      rw [j_mul] at h
      have px := lt_trans pr' ((mem_trace r x).mp hr)
      have k₁ := (scale_lt _ _ ps').mpr ((mem_trace r x).mp hr)
      have k₂ := (scale_lt _ _ px).mpr ((mem_trace s y).mp hs)
      rw [times_comm _ x, times_comm y x] at k₂
      exact lt_trans h (lt_trans k₁ k₂)

variable (em : ∀ p : Prop, p ∨ ¬p) (e : Complete E) (f : Complete F)
include em e f

theorem move_add (x y : El E) : move em e f (x + y) = move em e f x + move em e f y := by
  apply trace_inj em (complete_dense em f)
  apply trace_ext
  intro q
  rw [← mem_trace, ← mem_trace, move_trace, trace_sum (complete_dense em e),
    trace_sum (complete_dense em f), move_trace, move_trace]

theorem move_zero : move em e f 0 = 0 := by
  have h := move_rational em e f 0
  rw [j_zero, j_zero] at h
  exact h

theorem move_one : move em e f 1 = 1 := by
  have h := move_rational em e f 1
  rw [j_one, j_one] at h
  exact h

theorem move_neg (x : El E) : move em e f (-x) = -move em e f x := by
  apply neg_eq
  rw [plus_comm, ← move_add, plus_neg, move_zero]

theorem move_sub (x y : El E) : move em e f (x - y) = move em e f x - move em e f y := by
  change move em e f (x + -y) = move em e f x + -move em e f y
  rw [move_add, move_neg]

theorem move_nonneg {x : El E} (hx : 0 ≤ x) : 0 ≤ move em e f x := by
  rw [← move_zero em e f, ← move_le]
  exact hx

theorem move_mul_nonneg {x y : El E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    move em e f (x * y) = move em e f x * move em e f y := by
  apply trace_inj em (complete_dense em f)
  apply trace_ext
  intro q
  rw [← mem_trace, ← mem_trace, move_trace, trace_product (complete_dense em e) q hx hy,
    trace_product (complete_dense em f) q (move_nonneg em e f hx) (move_nonneg em e f hy),
    move_trace, move_trace]

omit em e f in
private theorem nonneg_neg {x : El E} (h : x ≤ 0) : 0 ≤ -x := by
  have k := (translate _ _ (-x)).mpr h
  rw [plus_neg, plus_comm 0, plus_zero] at k
  exact k

omit em e f in
private theorem neg_inj {x y : El F} (h : -x = -y) : x = y :=
  (neg_neg_el x).symm.trans ((congrArg Neg.neg h).trans (neg_neg_el y))

private theorem move_mul_right_nonneg (x : El E) {y : El E} (hy : 0 ≤ y) :
    move em e f (x * y) = move em e f x * move em e f y := by
  rcases comparable 0 x with hx | hx
  · exact move_mul_nonneg em e f hx hy
  have h := move_mul_nonneg em e f (nonneg_neg hx) hy
  rw [neg_times, move_neg, move_neg, neg_times] at h
  exact neg_inj h

theorem move_mul (x y : El E) : move em e f (x * y) = move em e f x * move em e f y := by
  rcases comparable 0 y with hy | hy
  · exact move_mul_right_nonneg em e f x hy
  have h := move_mul_right_nonneg em e f x (nonneg_neg hy)
  rw [times_neg, move_neg, move_neg, times_neg] at h
  exact neg_inj h

theorem move_ne_zero {x : El E} (h : x ≠ 0) : move em e f x ≠ 0 :=
  fun k => h (move_injective em e f (k.trans (move_zero em e f).symm))

theorem move_recip {x : El E} (h : x ≠ 0) :
    move em e f (recip x h) = recip (move em e f x) (move_ne_zero em e f h) :=
  map_recip (move_one em e f) (move_mul em e f) h _

theorem transport_embedding : Emb E F (transport E F) :=
  realize_embedding (move em e f) (transport_isFunction em e f) (move_value em e f)
    (move_zero em e f) (move_one em e f) (move_add em e f) (move_mul em e f) (move_le em e f)

end

end TratadoAnalisis.Chapter12
