import TratadoAnalisis.Cauchy.RationalApproximants
import TratadoAnalisis.Cauchy.RationalScale

/-!
# Diagonal racional canónica (§10.3.4–§10.3.5)

La diagonal aplica el selector a la escala fija. Una cola común controla
los dos errores del selector y la oscilación de la sucesión exterior.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.Recursion Integers.Order
open RationalSequences RationalConvergence RationalDistance CauchySequences
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.Multiplicative
open Rationals.TotalOrder Rationals.NoSupremumSqrtTwo Rationals.StrictOrder Rationals.Signs
open Rationals.Field Rationals.Division Rationals.PositiveProducts Rationals.IrrationalitySqrtTwo
open Rationals.AbsoluteValue Rationals.SqrtTwoSet Rationals.OrderDefinition

/-- La incrustación preserva el valor absoluto relacional (§10.3.3). -/
theorem rationalEmbedding_abs {q a : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (ha : a ∈ rationalsTA) (habs : RatAbs q a) :
    (rationalEmbedding q hq).IsAbsoluteValue (rationalEmbedding a ha) := by
  obtain ⟨nq, hnq, _, hcase, hqa, hnqa⟩ := habs
  have hnqQ := funcFoundational_value_mem ratNegGraph_isFunc hnq
  refine ⟨?_, (rationalEmbedding_le_iff q a hq ha).mp hqa, ?_⟩
  · rcases hcase with h | h
    · subst a
      exact Or.inl rfl
    · right
      subst a
      exact (rationalEmbedding_neg hq hnqQ hnq).symm
  · rw [rationalEmbedding_neg hq hnqQ hnq]
    exact (rationalEmbedding_le_iff nq a hnqQ ha).mp hnqa

private theorem abs_unique {x a b : CauchyQuotient.{u}}
    (ha : x.IsAbsoluteValue a) (hb : x.IsAbsoluteValue b) : a = b := by
  have hab : a.le b := by
    rcases ha.1 with rfl | rfl
    · exact hb.2.1
    · exact hb.2.2
  have hba : b.le a := by
    rcases hb.1 with rfl | rfl
    · exact ha.2.1
    · exact ha.2.2
  exact CauchyQuotient.le_antisymm hab hba

/-- La diferencia en valor absoluto es estrictamente menor que la tolerancia. -/
def WithinClassDistance (x y e : CauchyQuotient.{u}) : Prop :=
  ∃ a, (x.sub y).IsAbsoluteValue a ∧ a.lt e

theorem withinDistance_of_embedding_abs_sub_lt (em : ∀ p : Prop, p ∨ ¬p)
    {p q e : ZFSet.{u}} (hp : p ∈ rationalsTA) (hq : q ∈ rationalsTA) (he : e ∈ rationalsTA)
    (h : ∃ a : CauchyQuotient.{u},
      ((rationalEmbedding p hp).sub (rationalEmbedding q hq)).IsAbsoluteValue a ∧
        a.lt (rationalEmbedding e he)) :
    WithinDistance p q e := by
  obtain ⟨d, hd, hsub⟩ := ratSub_exists hp hq
  obtain ⟨r, hr, _⟩ := ratAbs_exists_unique hd
  have hrQ := (ratAbs_mem hr).2
  obtain ⟨a, habs, halt⟩ := h
  have hdiff := rationalEmbedding_sub hp hq hd hsub
  have hAbsD : (rationalEmbedding d hd).IsAbsoluteValue a := hdiff ▸ habs
  have haEq := abs_unique hAbsD (rationalEmbedding_abs hd hrQ hr)
  rw [haEq] at halt
  have hre := (rationalEmbedding_lt_iff em r e hrQ he).mpr halt
  exact ⟨r, ⟨d, hsub, hr⟩, hre⟩

private theorem add_right_cancel {x y z : CauchyQuotient.{u}}
    (h : x.add z = y.add z) : x = y := by
  have hh := congrArg (fun t : CauchyQuotient.{u} => t.add z.neg) h
  simpa only [CauchyQuotient.add_assoc, CauchyQuotient.add_neg, CauchyQuotient.add_zero] using hh

private theorem add_lt_add_right {x y : CauchyQuotient.{u}} (hxy : x.lt y)
    (z : CauchyQuotient.{u}) : (x.add z).lt (y.add z) :=
  ⟨CauchyQuotient.add_le_add_right hxy.1 z, fun h => hxy.2 (add_right_cancel h)⟩

private theorem le_lt_trans {x y z : CauchyQuotient.{u}}
    (hxy : x.le y) (hyz : y.lt z) : x.lt z := by
  refine ⟨CauchyQuotient.le_trans hxy hyz.1, ?_⟩
  intro hxz
  exact hyz.2 (CauchyQuotient.le_antisymm hyz.1 (hxz ▸ hxy))

private theorem lt_trans {x y z : CauchyQuotient.{u}} (hxy : x.lt y) (hyz : y.lt z) : x.lt z :=
  le_lt_trans hxy.1 hyz

private theorem sub_add_cancel (x y : CauchyQuotient.{u}) : (x.sub y).add y = x := by
  rw [CauchyQuotient.sub, CauchyQuotient.add_assoc, CauchyQuotient.neg_add, CauchyQuotient.add_zero]

private theorem add_add_neg_cancel (x y : CauchyQuotient.{u}) : (x.add y).add x.neg = y := by
  rw [CauchyQuotient.add_comm x y, CauchyQuotient.add_assoc, CauchyQuotient.add_neg, CauchyQuotient.add_zero]

private theorem neg_sub (x y : CauchyQuotient.{u}) : (x.sub y).neg = y.sub x := by
  apply add_right_cancel (z := x.sub y)
  rw [CauchyQuotient.neg_add]
  change CauchyQuotient.zero = (y.add x.neg).add (x.add y.neg)
  rw [CauchyQuotient.add_assoc, ← CauchyQuotient.add_assoc x.neg x y.neg,
    CauchyQuotient.neg_add, CauchyQuotient.zero_add, CauchyQuotient.add_neg]

private theorem within_iff_window (em : ∀ p : Prop, p ∨ ¬p) {x y e : CauchyQuotient.{u}} :
    WithinClassDistance x y e ↔ x.lt (y.add e) ∧ y.lt (x.add e) := by
  constructor
  · rintro ⟨a, ha, halt⟩
    have hd := le_lt_trans ha.2.1 halt
    have hnd := le_lt_trans ha.2.2 halt
    have hxy := add_lt_add_right hd y
    rw [sub_add_cancel, CauchyQuotient.add_comm e y] at hxy
    rw [neg_sub] at hnd
    have hyx := add_lt_add_right hnd x
    rw [sub_add_cancel, CauchyQuotient.add_comm e x] at hyx
    exact ⟨hxy, hyx⟩
  · rintro ⟨hxy, hyx⟩
    have hd := add_lt_add_right hxy y.neg
    rw [add_add_neg_cancel] at hd
    change (x.sub y).lt e at hd
    have hnd := add_lt_add_right hyx x.neg
    rw [add_add_neg_cancel] at hnd
    change (y.sub x).lt e at hnd
    rw [← neg_sub] at hnd
    obtain ⟨a, ha, _⟩ := CauchyQuotient.absoluteValue_exists_unique em (x.sub y)
    refine ⟨a, ha, ?_⟩
    rcases ha.1 with h | h
    · exact h.symm ▸ hd
    · exact h.symm ▸ hnd

theorem withinClassDistance_symm (em : ∀ p : Prop, p ∨ ¬p) {x y e : CauchyQuotient.{u}}
    (h : WithinClassDistance x y e) : WithinClassDistance y x e := by
  have hw := (within_iff_window em).mp h
  exact (within_iff_window em).mpr ⟨hw.2, hw.1⟩

theorem withinClassDistance_triangle (em : ∀ p : Prop, p ∨ ¬p)
    {x y z a b : CauchyQuotient.{u}} (hxy : WithinClassDistance x y a) (hyz : WithinClassDistance y z b) :
    WithinClassDistance x z (a.add b) := by
  have h1 := (within_iff_window em).mp hxy
  have h2 := (within_iff_window em).mp hyz
  apply (within_iff_window em).mpr
  constructor
  · have h := lt_trans h1.1 (add_lt_add_right h2.1 a)
    rw [CauchyQuotient.add_assoc, CauchyQuotient.add_comm b a] at h
    exact h
  · have h := lt_trans h2.2 (add_lt_add_right h1.2 b)
    rwa [CauchyQuotient.add_assoc] at h

/-- La cercanía se conserva al ampliar estrictamente la tolerancia. -/
theorem withinClassDistance_mono {x y e d : CauchyQuotient.{u}}
    (h : WithinClassDistance x y e) (hed : e.lt d) : WithinClassDistance x y d := by
  obtain ⟨a, ha, halt⟩ := h
  exact ⟨a, ha, lt_trans halt hed⟩

private theorem diagonal_three_segments (em : ∀ p : Prop, p ∨ ¬p)
    {x y : CauchyQuotient.{u}} {p q d dd e : ZFSet.{u}}
    (hp : p ∈ rationalsTA) (hq : q ∈ rationalsTA)
    (hd : d ∈ rationalsTA) (hdd : dd ∈ rationalsTA) (he : e ∈ rationalsTA)
    (hsumDD : RatAdd d d dd) (hsumE : RatAdd dd d e)
    (hApproxX : RationalApproximationWithin x (rationalEmbedding d hd) p hp)
    (hOsc : ∃ a : CauchyQuotient.{u}, (x.sub y).IsAbsoluteValue a ∧ a.lt (rationalEmbedding d hd))
    (hApproxY : RationalApproximationWithin y (rationalEmbedding d hd) q hq) :
    WithinDistance p q e := by
  have hpx := withinClassDistance_symm em hApproxX
  have hpy := withinClassDistance_triangle em hpx hOsc
  have hpq := withinClassDistance_triangle em hpy hApproxY
  rw [rationalEmbedding_add hd hd hdd hsumDD, rationalEmbedding_add hdd hd he hsumE] at hpq
  exact withinDistance_of_embedding_abs_sub_lt em hp hq he hpq

private theorem positive_third {e : ZFSet.{u}} (he : e ∈ rationalsTA)
    (h0e : RatLT ratZero e) :
    ∃ (d dd : ZFSet.{u}), d ∈ rationalsTA ∧ RatLT ratZero d ∧ dd ∈ rationalsTA ∧
      RatAdd d d dd ∧ RatAdd dd d e := by
  have htwo : (ratTwoTA : ZFSet.{u}) ∈ rationalsTA := ratTwoTA_mem_rationalsTA
  obtain ⟨three, hthree, hsum⟩ := ratAdd_exists htwo ratOne_mem_rationalsTA
  have htwo_lt_three := ratLT_add_left_local ratZero_mem_rationalsTA
    ratOne_mem_rationalsTA htwo ratZero_lt_one (ratAdd_zero_right_rel htwo) hsum
  have h0three := ratLE_lt_trans ratZero_mem_rationalsTA htwo hthree
    ratZero_lt_two_local.1 htwo_lt_three
  obtain ⟨d, hd, hdiv⟩ := ratDiv_exists he
    (mem_ratNonzeroTA_iff.mpr ⟨hthree, Ne.symm h0three.2⟩)
  have h0d := ratDiv_positive he hthree h0e h0three hdiv
  have hdmul := ratDiv_mul_denominator he hthree h0three hdiv
  obtain ⟨dd, hdd, hdtwo⟩ := ratMul_exists hd htwo
  have hdouble := ratTwo_mul_as_add_local hd (ratMul_comm_rel hd htwo hdtwo)
  obtain ⟨r, _, htriple⟩ := ratAdd_exists hdd hd
  have hdone := ratMul_comm_rel ratOne_mem_rationalsTA hd (ratMul_one_left_rel hd)
  have her := ratMul_add_left hd htwo ratOne_mem_rationalsTA hsum hdmul hdtwo hdone htriple
  exact ⟨d, dd, hd, h0d, hdd, hdouble, her.symm ▸ htriple⟩

/-- Diagonal por aplicación del selector a la escala canónica. -/
def diagC (em : ∀ p : Prop, p ∨ ¬p) (s : ZFSet.{u}) : ZFSet.{u} :=
  rationalApproximationSequence em s rationalScaleSequence

theorem diagC_mem (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) : diagC em s ∈ rationalSequences :=
  rationalApproximationSequence_mem em hs rationalScaleSequence_mem

/-- El valor de la diagonal es el del mismo selector con la tolerancia de la escala. -/
theorem diagC_value_iff (em : ∀ p : Prop, p ∨ ¬p) {s n e q : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}}
    (hx : CauchyRealSequenceValue s n x.val) (hscale : SequenceValue rationalScaleSequence n e)
    (he : e ∈ rationalsTA) :
    SequenceValue (diagC em s) n q ↔ q = (rationalApproximation em x he).val := by
  have hv : SequenceValue (diagC em s) n (rationalApproximation em x he).val :=
    rationalApproximationSequence_value em hn hx hscale he
  constructor
  · intro hq
    exact sequenceValue_unique (diagC_mem em hs) hn hq hv
  · rintro rfl
    exact hv

theorem diagC_approximation (em : ∀ p : Prop, p ∨ ¬p) {s n e q : ZFSet.{u}}
    (hs : s ∈ cauchyRealSequences) (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}}
    (hx : CauchyRealSequenceValue s n x.val) (hscale : SequenceValue rationalScaleSequence n e)
    (hq : SequenceValue (diagC em s) n q) :
    ∃ (he : e ∈ rationalsTA) (hq' : q ∈ rationalsTA),
      RationalApproximationWithin x (rationalEmbedding e he) q hq' :=
  rationalApproximationSequence_correct em hs rationalScaleSequence_mem hn hx hscale
    (rationalScaleSequence_positive hscale) hq

/-- La diagonal de una sucesión internamente de Cauchy es racionalmente de Cauchy. -/
theorem diagC_mem_cauchySequences (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}}
    (hs : IsCauchyInQuotient s) : diagC em s ∈ cauchySequences := by
  have hsSeq := hs.1
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨diagC_mem em hsSeq, ?_⟩
  intro e he h0e
  obtain ⟨d, dd, hd, h0d, hdd, hsumDD, hsumE⟩ := positive_third he h0e
  obtain ⟨N₀, hN₀, hscale⟩ := rationalScale_eventually_lt hd h0d
  obtain ⟨N₁, hN₁, hosc⟩ := ((isCauchyInQuotient_iff_rational em).mp hs).2 d hd h0d
  obtain ⟨N, hN, hN₀N, hN₁N⟩ := common_upper_index hN₀ hN₁
  have happ : ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ q : ZFSet.{u}, SequenceValue (diagC em s) n q →
        ∃ x : CauchyQuotient.{u}, CauchyRealSequenceValue s n x.val ∧
          ∃ hq : q ∈ rationalsTA, RationalApproximationWithin x (rationalEmbedding d hd) q hq := by
    intro n hn hNn q hq
    obtain ⟨x, ⟨hx, hxv⟩, _⟩ := cauchyRealSequenceValue_exists_unique hsSeq hn
    obtain ⟨δ, ⟨_, hδv⟩, _⟩ := sequenceValue_exists_unique rationalScaleSequence_mem hn
    obtain ⟨hδ, hqQ, a, habs, haδ⟩ := diagC_approximation em hsSeq hn
      (x := ⟨x, hx⟩) hxv hδv hq
    have hδd := (rationalEmbedding_lt_iff em δ d hδ hd).mp
      (hscale n hn (tail_index_trans hN₀N hNn) δ hδv)
    exact ⟨⟨x, hx⟩, hxv, hqQ, a, habs, lt_trans haδ hδd⟩
  refine ⟨N, hN, ?_⟩
  intro m n hm hn hNm hNn p q hpv hqv
  obtain ⟨x, hxv, hp, hpx⟩ := happ m hm hNm p hpv
  obtain ⟨y, hyv, hq, hqy⟩ := happ n hn hNn q hqv
  have hxy := hosc m n hm hn (tail_index_trans hN₁N hNm) (tail_index_trans hN₁N hNn) x y hxv hyv
  exact diagonal_three_segments em hp hq hd hdd he hsumDD hsumE hpx hxy hqy

/-- Clase de la diagonal de una sucesión internamente de Cauchy. -/
def diagCClass (em : ∀ p : Prop, p ∨ ¬p) {s : ZFSet.{u}} (hs : IsCauchyInQuotient s) :
    CauchyQuotient.{u} :=
  CauchyQuotient.ofSequence ⟨diagC em s, diagC_mem_cauchySequences em hs⟩

end TratadoAnalisis.Cauchy
