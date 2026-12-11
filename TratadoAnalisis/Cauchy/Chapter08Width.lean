import TratadoAnalisis.Cauchy.Chapter08FractionCodes
import TratadoAnalisis.Cauchy.SequentialIncompleteness

/-! Búsqueda de la primera anchura estrictamente menor que la tolerancia. -/

namespace TratadoAnalisis.Cauchy.Chapter08Width

universe u

open TratadoAnalisis.Cauchy.Bisection
open TratadoAnalisis.Cauchy.BisectionInvariants
open TratadoAnalisis.Cauchy.BisectionWidths
open TratadoAnalisis.Cauchy.CauchySequences (IsCauchyModulus PairTailProperty)
open TratadoAnalisis.Cauchy.Chapter08FractionCodes
open TratadoAnalisis.Cauchy.RationalConvergence (WithinDistance positiveRationals mem_positiveRationals_iff)
open TratadoAnalisis.Cauchy.RationalDistance
open TratadoAnalisis.Cauchy.RationalSequences
open TratadoAnalisis.Cauchy.SequentialIncompleteness
open TratadoAnalisis.Foundations.FunctionSpace (FunctionValue)
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Integers.Order (NatLETA NatLETA_natEncode_iff)
open TratadoAnalisis.Integers.Trichotomy (compareIntCodes)
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Foundational (omegaTA)
open TratadoAnalisis.Naturals.OrderedArithmetic (compareNatCodes_spec)
open TratadoAnalisis.Rationals.AbsoluteValue (ratLE_lt_trans)
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Construction (rationalsTA)
open TratadoAnalisis.Rationals.Division (RatDiv_unique)
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.Field (mem_ratNonzeroTA_iff)
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.NatEmbedding
open TratadoAnalisis.Rationals.OrderDefinition (RatLE)
open TratadoAnalisis.Rationals.OrderedFieldCompatibility (ratLE_mul_nonnegative_compat)
open TratadoAnalisis.Rationals.Signs (ratSub_exists)
open TratadoAnalisis.Rationals.TotalOrder

private def widthSearch (e : FractionCodes) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 =>
    if compareRatCodes (dyadicFraction start) e = .lt then start
    else widthSearch e (start + 1) fuel

/-- Busca desde cero hasta el primer componente del denominador normalizado.
    La especificación requiere una tolerancia estrictamente positiva. -/
def firstWidthIndex (e : FractionCodes) : Nat :=
  widthSearch e 0 (normalizeDenominator e).den.1

private theorem normalize_of_positive_den (q : FractionCodes) (h : q.den.2 < q.den.1) :
    normalizeDenominator q = q :=
  if_neg (Nat.not_lt_of_ge h.le)

private theorem compare_dyadic_normalized_lt (q : FractionCodes) (h : q.den.2 < q.den.1)
    (n : Nat) :
    compareRatCodes (dyadicFraction n) q = .lt ↔
      q.den.1 + q.num.2 * (2 ^ n) < q.num.1 * (2 ^ n) + q.den.2 := by
  have hnormalized : normalizeDenominator (dyadicFraction n) = dyadicFraction n :=
    normalize_of_positive_den _ (Nat.two_pow_pos n)
  simp only [compareRatCodes, hnormalized, normalize_of_positive_den q h]
  simp only [dyadicFraction, mulIntCodes, compareIntCodes, Nat.zero_mul, Nat.one_mul,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  exact (compareNatCodes_spec _ _).1

private theorem compare_zero_normalized_lt (q : FractionCodes) (h : q.den.2 < q.den.1) :
    compareRatCodes (fractionOfNat 0) q = .lt ↔ q.num.2 < q.num.1 := by
  have hnormalized : normalizeDenominator (fractionOfNat 0) = fractionOfNat 0 :=
    normalize_of_positive_den _ (by decide)
  simp only [compareRatCodes, hnormalized, normalize_of_positive_den q h]
  simp only [fractionOfNat, mulIntCodes, compareIntCodes, Nat.zero_mul, Nat.mul_one,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  exact (compareNatCodes_spec _ _).1

private theorem compare_at_bound (e : FractionCodes) (he : RatLT ratZero (ratClassOfCodes.{u} e)) :
    compareRatCodes (dyadicFraction (normalizeDenominator e).den.1) e = .lt := by
  let q := normalizeDenominator e
  have hq := normalizeDenominator_pos e
  have hclass : ratClassOfCodes.{u} q = ratClassOfCodes e := normalizeDenominator_class e
  have hpositive : RatLT ratZero (ratClassOfCodes.{u} q) := by simpa only [hclass] using he
  have hz : compareRatCodes (fractionOfNat 0) q = .lt :=
    (TA_PRO_00172_compare_codes_spec.{u} _ _ .lt).mpr
      (by simpa only [RatComparisonHolds, ratClassOfCodes_zero] using hpositive)
  have hn : q.num.2 + 1 ≤ q.num.1 := (compare_zero_normalized_lt q hq).mp hz
  have hpow : q.den.1 + 1 ≤ 2 ^ q.den.1 := nat_succ_le_pow_two _
  have hmul := Nat.mul_le_mul_right (2 ^ q.den.1) hn
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hcomp := (compare_dyadic_normalized_lt q hq q.den.1).mpr (by omega)
  exact (compareRatCodes_congr.{u} rfl hclass).symm.trans hcomp

private theorem widthSearch_spec (e : FractionCodes) (fuel start : Nat)
    (hbound : compareRatCodes (dyadicFraction (start + fuel)) e = .lt) :
    compareRatCodes (dyadicFraction (widthSearch e start fuel)) e = .lt ∧
    start ≤ widthSearch e start fuel ∧ widthSearch e start fuel ≤ start + fuel ∧
    ∀ n, start ≤ n → n < widthSearch e start fuel → compareRatCodes (dyadicFraction n) e ≠ .lt := by
  induction fuel generalizing start with
  | zero =>
    simp only [widthSearch, Nat.add_zero] at *
    exact ⟨hbound, Nat.le_refl _, Nat.le_refl _, fun _ hn hk => (Nat.not_lt_of_ge hn hk).elim⟩
  | succ fuel ih =>
    rw [widthSearch]
    split
    next h =>
      exact ⟨h, Nat.le_refl _, Nat.le_add_right _ _, fun _ hn hk => (Nat.not_lt_of_ge hn hk).elim⟩
    next h =>
      have eBound : start + (fuel + 1) = start + 1 + fuel := by omega
      rw [eBound] at hbound
      obtain ⟨hfound, hlo, hhi, hmin⟩ := ih (start + 1) hbound
      refine ⟨hfound, Nat.le_trans (Nat.le_succ _) hlo, by simpa only [eBound] using hhi, ?_⟩
      intro n hstart hn
      rcases Nat.eq_or_lt_of_le hstart with eq | hgt
      · exact eq ▸ h
      · exact hmin n hgt hn

/-- La búsqueda encuentra el primer exponente cuyo código pasa la comparación estricta. -/
theorem firstWidthIndex_compare (e : FractionCodes) (he : RatLT ratZero (ratClassOfCodes.{u} e)) :
    compareRatCodes (dyadicFraction (firstWidthIndex e)) e = .lt ∧
    firstWidthIndex e ≤ (normalizeDenominator e).den.1 ∧
    ∀ n, n < firstWidthIndex e → compareRatCodes (dyadicFraction n) e ≠ .lt := by
  obtain ⟨hfound, _, hhi, hmin⟩ := widthSearch_spec e (normalizeDenominator e).den.1 0
    (by simpa only [Nat.zero_add] using compare_at_bound e he)
  exact ⟨hfound, by simpa only [firstWidthIndex, Nat.zero_add] using hhi, fun n => hmin n (Nat.zero_le _)⟩

/-- El exponente depende de la tolerancia racional, aunque la cota de búsqueda
    pueda variar al cambiar su representante. -/
theorem firstWidthIndex_congr {e f : FractionCodes}
    (h : ratClassOfCodes.{u} e = ratClassOfCodes f)
    (he : RatLT ratZero (ratClassOfCodes.{u} e)) : firstWidthIndex e = firstWidthIndex f := by
  have hf : RatLT ratZero (ratClassOfCodes.{u} f) := h ▸ he
  have hE := firstWidthIndex_compare e he
  have hF := firstWidthIndex_compare f hf
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hlt => hE.2.2 _ hlt ((compareRatCodes_congr.{u} rfl h).trans hF.1))
  · exact Nat.le_of_not_gt (fun hlt => hF.2.2 _ hlt ((compareRatCodes_congr.{u} rfl h).symm.trans hE.1))

private theorem natRational_mem_of_code (n : Nat) :
    natRational (natEncode n : ZFSet.{u}) ∈ rationalsTA := natRational_mem (natEncode_mem_omegaTA n)

/-- La anchura del grafo coincide con la clase del código `1/2^n`. -/
theorem dyadicFraction_eq_width (n : Nat) {d : ZFSet.{u}} (hd : BisectWidth (natEncode n) d) :
    ratClassOfCodes (dyadicFraction n) = d := by
  have hpositive : RatLT ratZero (natRational (natEncode (2 ^ n) : ZFSet.{u})) :=
    (TA_COR_00008_natRational_strict_order_iff (natEncode_mem_omegaTA 0) (natEncode_mem_omegaTA _)).mp
      ⟨(NatLETA_natEncode_iff 0 _).mpr (Nat.zero_le _),
        fun h => (Nat.ne_of_gt (Nat.two_pow_pos n)) (natEncode_injective h).symm⟩
  have hden := mem_ratNonzeroTA_iff.mpr
    ⟨natRational_mem_of_code (2 ^ n), fun h => hpositive.2 h.symm⟩
  exact RatDiv_unique ratOne_mem_rationalsTA hden (dyadicFraction_spec n) (dyadic_width_division n hd)

/-- Estimación auxiliar de §8.7.5. También vale en el índice cero. -/
theorem nat_mul_bisectWidth_le_one {n d p : ZFSet.{u}} (hn : n ∈ omegaTA)
    (hd : BisectWidth n d) (hp : RatMul (natRational n) d p) : RatLE p ratOne := by
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  have hnat : k ≤ 2 ^ k := (Nat.le_succ _).trans (nat_succ_le_pow_two _)
  have hle := (TA_COR_00008_natRational_order_iff (natEncode_mem_omegaTA k)
    (natEncode_mem_omegaTA (2 ^ k))).mp ((NatLETA_natEncode_iff k (2 ^ k)).mpr hnat)
  exact ratLE_mul_nonnegative_compat (natRational_mem_of_code k) (natRational_mem_of_code (2 ^ k))
    (bisectWidth_mem hd) hle (bisectWidth_positive hn hd).1 hp (dyadic_width_product k hd)

/-- Una comparación en códigos caracteriza la desigualdad de anchura del grafo. -/
theorem compare_dyadic_iff_width_lt (e : FractionCodes) (n : Nat) {d : ZFSet.{u}}
    (hd : BisectWidth (natEncode n) d) :
    compareRatCodes (dyadicFraction n) e = .lt ↔ RatLT d (ratClassOfCodes.{u} e) := by
  simpa only [RatComparisonHolds, dyadicFraction_eq_width n hd] using
    TA_PRO_00172_compare_codes_spec.{u} (dyadicFraction n) e .lt

/-- Primer índice que cumple la cota de anchura en el orden conjuntista. -/
theorem firstWidthIndex_minimal (e : FractionCodes) (he : RatLT ratZero (ratClassOfCodes.{u} e))
    {n d : ZFSet.{u}} (hn : n ∈ omegaTA) (hd : BisectWidth n d)
    (hlt : RatLT d (ratClassOfCodes.{u} e)) : NatLETA (natEncode (firstWidthIndex e)) n := by
  obtain ⟨k, rfl⟩ := exists_natEncode_eq_of_mem hn
  exact (NatLETA_natEncode_iff _ _).mpr (Nat.le_of_not_gt (fun hk =>
    (firstWidthIndex_compare e he).2.2 _ hk ((compare_dyadic_iff_width_lt e k hd).mpr hlt)))

private theorem bisectWidth_le_of_index_le {n k d s : ZFSet.{u}}
    (hn : n ∈ omegaTA) (hk : k ∈ omegaTA) (hnk : NatLETA n k)
    (hd : BisectWidth n d) (hs : BisectWidth k s) : RatLE s d := by
  obtain ⟨a,b,hab,hd⟩ := hd
  obtain ⟨x,y,hxy,hs⟩ := hs
  have h := TA_LEM_00030_nested hn hk hnk hab hxy
  have ha := bisectAt_mem hab
  have hx := bisectAt_mem hxy
  exact difference_le_interval_width hx.2 hx.1 ha.1 ha.2 h.2.2 h.1 hs hd

/-- La cota estricta persiste desde el índice calculado, por anidamiento. -/
theorem firstWidthIndex_widths_small (e : FractionCodes) (he : RatLT ratZero (ratClassOfCodes.{u} e))
    {n d : ZFSet.{u}} (hn : n ∈ omegaTA) (hnN : NatLETA (natEncode (firstWidthIndex e)) n)
    (hd : BisectWidth n d) : RatLT ratZero d ∧ RatLT d (ratClassOfCodes.{u} e) := by
  have hN := (natEncode_mem_omegaTA (firstWidthIndex e) : (natEncode (firstWidthIndex e) : ZFSet.{u}) ∈ omegaTA)
  obtain ⟨s, hs⟩ := bisectWidth_exists hN
  have hlt := (compare_dyadic_iff_width_lt e _ hs).mp (firstWidthIndex_compare e he).1
  exact ⟨bisectWidth_positive hn hd,
    ratLE_lt_trans (bisectWidth_mem hd) (bisectWidth_mem hs) (ratClassOfCodes_mem e)
      (bisectWidth_le_of_index_le hN hn hnN hs hd) hlt⟩

/-- El primer índice de anchura es un módulo de Cauchy para la tolerancia dada. -/
theorem firstWidthIndex_cauchy_tail (e : FractionCodes) (he : RatLT ratZero (ratClassOfCodes.{u} e)) :
    PairTailProperty lowerBisection (natEncode (firstWidthIndex e))
      (fun x y => WithinDistance x y (ratClassOfCodes.{u} e)) := by
  have hN := (natEncode_mem_omegaTA (firstWidthIndex e) : (natEncode (firstWidthIndex e) : ZFSet.{u}) ∈ omegaTA)
  obtain ⟨a, b, hbase⟩ := bisectAt_exists hN
  have hab := bisectAt_mem hbase
  obtain ⟨d, hdQ, hd⟩ := ratSub_exists hab.2 hab.1
  have hde := (compare_dyadic_iff_width_lt e _ ⟨a,b,hbase,hd⟩).mp (firstWidthIndex_compare e he).1
  intro m n hm hn hNm hNn x y hx hy
  obtain ⟨p, p', hp⟩ := bisectAt_exists hm
  obtain ⟨q, q', hq⟩ := bisectAt_exists hn
  have ex := sequenceValue_unique lowerBisection_mem hm hx (bisectAt_values hm hp).1
  have ey := sequenceValue_unique lowerBisection_mem hn hy (bisectAt_values hn hq).1
  subst x
  subst y
  have hpQ := bisectAt_mem hp
  have hqQ := bisectAt_mem hq
  have h1 := TA_LEM_00030_nested hN hm hNm hbase hp
  have h2 := TA_LEM_00030_nested hN hn hNn hbase hq
  have hpb := ratLE_trans hpQ.1 hpQ.2 hab.2 h1.2.1.1 h1.2.2
  have hqb := ratLE_trans hqQ.1 hqQ.2 hab.2 h2.2.1.1 h2.2.2
  obtain ⟨r, hr, _⟩ := distance_exists_unique hpQ.1 hqQ.1
  have hrd := distance_le_interval_width hpQ.1 hqQ.1 hab.1 hab.2 h1.1 hpb h2.1 hqb hr hd
  exact ⟨r, hr, ratLE_lt_trans (distance_mem hr) hdQ (ratClassOfCodes_mem e) hrd hde⟩

private def widthModulusValue (e N : ZFSet.{u}) : Prop :=
  ∃ p : FractionCodes, ratClassOfCodes p = e ∧ N = natEncode (firstWidthIndex p)

/-- Grafo del módulo conjuntista inducido por la búsqueda sobre códigos. -/
def bisectionCauchyModulus : ZFSet.{u} :=
  functionOfRelation positiveRationals omegaTA widthModulusValue

theorem bisectionCauchyModulus_value (e : FractionCodes)
    (he : RatLT ratZero (ratClassOfCodes.{u} e)) :
    FunctionValue positiveRationals omegaTA bisectionCauchyModulus (ratClassOfCodes.{u} e)
      (natEncode (firstWidthIndex e)) :=
  functionOfRelation_value_iff.mpr
    ⟨mem_positiveRationals_iff.mpr ⟨ratClassOfCodes_mem e, he⟩, natEncode_mem_omegaTA _, e, rfl, rfl⟩

/-- El grafo es el de un módulo de Cauchy de la sucesión inferior. -/
theorem bisectionCauchyModulus_isModulus :
    IsCauchyModulus (lowerBisection : ZFSet.{u}) bisectionCauchyModulus := by
  refine ⟨lowerBisection_mem, functionOfRelation_mem ?_, ?_⟩
  · intro e he
    obtain ⟨heQ, hepos⟩ := mem_positiveRationals_iff.mp he
    obtain ⟨p, rfl⟩ := exists_fractionCodes_of_mem heQ
    refine ⟨natEncode (firstWidthIndex p), ⟨natEncode_mem_omegaTA _, p, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, q, hqp, rfl⟩
    exact congrArg natEncode (firstWidthIndex_congr hqp.symm hepos).symm
  · intro e N he hv
    obtain ⟨_, _, p, hp, rfl⟩ := functionOfRelation_value_iff.mp hv
    subst e
    exact firstWidthIndex_cauchy_tail p (mem_positiveRationals_iff.mp he).2

end TratadoAnalisis.Cauchy.Chapter08Width
