import TratadoAnalisis.Dedekind.AlphaTwo
import TratadoAnalisis.Rationals.ExecutableTrichotomy

/-! La fórmula cuadrática, su test sobre representantes dados y el testigo
que separa la cortadura de cada sección racional. -/

namespace TratadoAnalisis.Dedekind.Chapter05AlphaTwo

universe u

open TratadoAnalisis.Dedekind.AlphaTwo
open TratadoAnalisis.Dedekind.AlphaTwoPrep
open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Operations (intZero)
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.Recursion (mem_cartesianProductFoundational)
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.IntegerPrep
open TratadoAnalisis.Rationals.IrrationalitySqrtTwo
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.OrderDefinition
open TratadoAnalisis.Rationals.SqrtTwoSet
open TratadoAnalisis.Rationals.TotalOrder
open TratadoAnalisis.Rationals.Trichotomy

theorem mem_alphaTwoCut_iff_square {q : ZFSet.{u}} :
    q ∈ alphaTwoCut ↔ q ∈ rationalsTA ∧
      (RatLT q ratZero ∨ RatLE ratZero q ∧
        ∃ qq : ZFSet.{u}, RatMul q q qq ∧ RatLT qq ratTwoTA) := by
  constructor
  · rintro h
    obtain ⟨hq, hneg | hset⟩ := TA_DEF_00082_mem_alphaTwoCut_iff.mp h
    · exact ⟨hq, Or.inl hneg⟩
    · exact ⟨hq, Or.inr (TA_DEF_00066_mem_sqrtTwoSet_iff.mp hset).2⟩
  · rintro ⟨hq, hneg | hsquare⟩
    · exact alphaTwoCut_mem_of_negative hq hneg
    · exact TA_DEF_00082_mem_alphaTwoCut_iff.mpr
        ⟨hq, Or.inr (TA_DEF_00066_mem_sqrtTwoSet_iff.mpr ⟨hq, hsquare⟩)⟩

private theorem cross_lt_square_sum {a b : Nat} (h : b < a) :
    a * b + b * a < a * a + b * b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  have hd : 0 < d := by
    cases d with
    | zero => exact (Nat.lt_irrefl b (by simpa only [Nat.add_zero] using h)).elim
    | succ d => exact Nat.zero_lt_succ d
  have hdd : 0 < d * d := Nat.mul_pos hd hd
  calc
    (b + d) * b + b * (b + d) = b * b + b * b + (d * b + b * d) := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ < (b * b + b * b + (d * b + b * d)) + d * d := Nat.lt_add_of_pos_right hdd
    _ = (b + d) * (b + d) + b * b := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl

private theorem square_den_ne {p : Nat × Nat} (hp : p.1 ≠ p.2) :
    (mulIntCodes p p).1 ≠ (mulIntCodes p p).2 := by
  obtain ⟨a, b⟩ := p
  change a * a + b * b ≠ a * b + b * a
  rcases Nat.lt_or_gt_of_ne hp with h | h
  · apply Nat.ne_of_gt
    calc
      a * b + b * a = b * a + a * b := Nat.add_comm _ _
      _ < b * b + a * a := cross_lt_square_sum h
      _ = a * a + b * b := Nat.add_comm _ _
  · exact Nat.ne_of_gt (cross_lt_square_sum h)

/-- El cuadrado usa el producto de diferencias formales para ambos componentes. -/
def squareFractionCodes (p : FractionCodes) : FractionCodes :=
  ⟨mulIntCodes p.num p.num, mulIntCodes p.den p.den, square_den_ne p.den_ne⟩

private theorem intClassOfCodes_mem (p : Nat × Nat) :
    intClassOfCodes.{u} p ∈ integersTA :=
  intClass_mem_integersTA (mem_cartesianProductFoundational.mpr
    ⟨natEncode_mem_omegaTA p.1, natEncode_mem_omegaTA p.2⟩)

private theorem denominatorClass_nonzero (p : FractionCodes) :
    intClassOfCodes.{u} p.den ∈ intNonzeroTA := by
  refine mem_intNonzeroTA_iff.mpr ⟨intClassOfCodes_mem p.den, fun h => p.den_ne ?_⟩
  have he := (TA_PRO_00038_natEncode_class_eq_iff p.den.1 p.den.2 0 0).mp h
  simpa only [Nat.add_zero] using he

theorem squareFractionCodes_value (p : FractionCodes) :
    RatMul (ratClassOfCodes.{u} p) (ratClassOfCodes.{u} p)
      (ratClassOfCodes.{u} (squareFractionCodes p)) :=
  ratMulGraph_classes (intClassOfCodes_mem p.num) (denominatorClass_nonzero p)
    (intClassOfCodes_mem p.num) (denominatorClass_nonzero p)
    (intMulGraph_natEncode_classes p.num.1 p.num.2 p.num.1 p.num.2)
    (intMulGraph_natEncode_classes p.den.1 p.den.2 p.den.1 p.den.2)

private def zeroCodes : FractionCodes := ⟨(0, 0), (1, 0), by decide⟩
private def twoCodes : FractionCodes := ⟨(2, 0), (1, 0), by decide⟩

/-- Test de pertenencia para un representante racional suministrado. -/
def alphaTwoMemCodes (p : FractionCodes) : Bool :=
  (compareRatCodes p zeroCodes == .lt) ||
    (compareRatCodes (squareFractionCodes p) twoCodes == .lt)

theorem alphaTwoMemCodes_spec (p : FractionCodes) :
    alphaTwoMemCodes p = true ↔ ratClassOfCodes.{u} p ∈ alphaTwoCut := by
  have hsign : compareRatCodes p zeroCodes = .lt ↔ RatLT (ratClassOfCodes.{u} p) ratZero :=
    TA_PRO_00172_compare_codes_spec p zeroCodes .lt
  have hsquare : compareRatCodes (squareFractionCodes p) twoCodes = .lt ↔
      RatLT (ratClassOfCodes.{u} (squareFractionCodes p)) ratTwoTA :=
    TA_PRO_00172_compare_codes_spec (squareFractionCodes p) twoCodes .lt
  have hp := ratClassOfCodes_mem.{u} p
  rw [mem_alphaTwoCut_iff_square]
  simp only [alphaTwoMemCodes, Bool.or_eq_true, beq_iff_eq, hsign, hsquare]
  constructor
  · rintro (hneg | hsquare)
    · exact ⟨hp, Or.inl hneg⟩
    · rcases TA_PRO_00172_rational_trichotomy hp ratZero_mem_rationalsTA with hneg | he | hpos
      · exact ⟨hp, Or.inl hneg⟩
      · exact ⟨hp, Or.inr ⟨by rw [he]; exact ratLE_refl ratZero_mem_rationalsTA,
          _, squareFractionCodes_value p, hsquare⟩⟩
      · exact ⟨hp, Or.inr ⟨hpos.1, _, squareFractionCodes_value p, hsquare⟩⟩
  · rintro ⟨_, hneg | ⟨_, q, hq, hlt⟩⟩
    · exact Or.inl hneg
    · have he := RatMul_unique hp hp hq (squareFractionCodes_value p)
      exact Or.inr (he ▸ hlt)

theorem alphaTwoMemCodes_congr {p q : FractionCodes}
    (h : ratClassOfCodes.{u} p = ratClassOfCodes.{u} q) :
    alphaTwoMemCodes p = alphaTwoMemCodes q := by
  apply Bool.eq_iff_iff.mpr
  rw [alphaTwoMemCodes_spec.{u}, alphaTwoMemCodes_spec.{u}, h]

private theorem ratPairOfCodes_mem (p : FractionCodes) : ratPairOfCodes.{u} p ∈ ratDomain :=
  mem_ratDomain_iff.mpr ⟨_, _, intClassOfCodes_mem p.num, denominatorClass_nonzero p, rfl⟩

theorem alphaTwoMemCodes_respects_ratRel {p q : FractionCodes}
    (h : ratRel (ratPairOfCodes.{u} p) (ratPairOfCodes.{u} q)) :
    alphaTwoMemCodes p = alphaTwoMemCodes q :=
  alphaTwoMemCodes_congr ((TA_PRO_00053_ratClass_eq_iff (ratPairOfCodes_mem p)
    (ratPairOfCodes_mem q)).mpr h)

/-- Las perturbaciones racionales proporcionan un testigo de la diferencia
para cada sección. La existencia no requiere extraer un nombre racional. -/
theorem alphaTwoCut_rationalSection_distinguishing_member {a : ZFSet.{u}}
    (ha : a ∈ rationalsTA) :
    ∃ b ∈ rationalsTA,
      (b ∈ alphaTwoCut ∧ b ∉ rationalSection a) ∨
      (b ∈ rationalSection a ∧ b ∉ alphaTwoCut) := by
  have hnonpos (ha0 : RatLE a ratZero) :
      ratZero ∉ rationalSection a := by
    intro hm
    have h0a := (TA_DEF_00081_mem_rationalSection_iff.mp hm).2
    exact h0a.2 (ratLE_antisymm ratZero_mem_rationalsTA ha h0a.1 ha0)
  rcases TA_PRO_00172_rational_trichotomy ha ratZero_mem_rationalsTA with ha0 | he | h0a
  · exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inl ⟨alphaTwoCut_zero_mem, hnonpos ha0.1⟩⟩
  · exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inl ⟨alphaTwoCut_zero_mem,
      hnonpos (by rw [he]; exact ratLE_refl ratZero_mem_rationalsTA)⟩⟩
  · obtain ⟨aa, haaQ, haa⟩ := ratMul_exists ha ha
    rcases TA_PRO_00172_rational_trichotomy haaQ ratTwoTA_mem_rationalsTA with hlt | he | hgt
    · exact ⟨a, ha, Or.inl
        ⟨mem_alphaTwoCut_iff_square.mpr ⟨ha, Or.inr ⟨h0a.1, aa, haa, hlt⟩⟩,
          fun hm => (TA_DEF_00081_mem_rationalSection_iff.mp hm).2.2 rfl⟩⟩
    · exact (TA_THM_00032_no_rational_square_two ⟨a, aa, ha, haa, he⟩).elim
    · obtain ⟨b, hb, h0b, hba, bb, hbb, hTwoBB⟩ := positive_square_two_separator ha h0a haa hgt
      exact ⟨b, hb, Or.inr ⟨TA_DEF_00081_mem_rationalSection_iff.mpr ⟨hb, hba⟩,
        alphaTwoCut_not_mem_of_square_above hb h0b hbb hTwoBB⟩⟩

end TratadoAnalisis.Dedekind.Chapter05AlphaTwo
