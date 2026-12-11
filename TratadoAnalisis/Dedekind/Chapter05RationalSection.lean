import TratadoAnalisis.Dedekind.RationalSection
import TratadoAnalisis.Rationals.ExecutableTrichotomy

/-! Pertenencia sobre nombres racionales y diferencia entre una clase y su sección. -/

namespace TratadoAnalisis.Dedekind.Chapter05RationalSection

universe u

open TratadoAnalisis.Dedekind.Definition
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations (intZero)
open TratadoAnalisis.Integers.Trichotomy (intClassOfCodes)
open TratadoAnalisis.Naturals.ArithmeticBridge (natEncode_mem_omegaTA)
open TratadoAnalisis.Naturals.Recursion (mem_cartesianProductFoundational)
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.ExecutableTrichotomy
open TratadoAnalisis.Rationals.IntegerPrep

/-- El comparador existente decide pertenencia a una sección cuando recibe
    nombres para el racional consultado y para el extremo de la sección. -/
theorem compareRatCodes_lt_iff_mem_section (p q : FractionCodes) :
    compareRatCodes p q = .lt ↔ ratClassOfCodes.{u} p ∈ rationalSection (ratClassOfCodes.{u} q) := by
  rw [TA_DEF_00081_mem_rationalSection_iff]
  exact (TA_PRO_00172_compare_codes_spec p q .lt).trans
    ⟨fun h => ⟨ratClassOfCodes_mem p, h⟩, And.right⟩

private theorem ratPairOfCodes_mem_self (p : FractionCodes) :
    ratPairOfCodes.{u} p ∈ ratClassOfCodes.{u} p := by
  have hInt (c : Nat × Nat) : intClassOfCodes.{u} c ∈ integersTA :=
    intClass_mem_integersTA (mem_cartesianProductFoundational.mpr
      ⟨natEncode_mem_omegaTA c.1, natEncode_mem_omegaTA c.2⟩)
  have hne : intClassOfCodes.{u} p.den ≠ intZero := by
    intro he
    apply p.den_ne
    simpa only [Nat.add_zero] using
      (TA_PRO_00038_natEncode_class_eq_iff p.den.1 p.den.2 0 0).mp he
  have hdom : ratPairOfCodes.{u} p ∈ ratDomain :=
    mem_ratDomain_iff.mpr ⟨_, _, hInt p.num, mem_intNonzeroTA_iff.mpr ⟨hInt p.den, hne⟩, rfl⟩
  exact mem_ratClass.mpr ⟨hdom, ratRel_refl hdom⟩

private def scaleFraction (p : FractionCodes) (k : Nat) (hk : 0 < k) : FractionCodes :=
  ⟨(p.num.1 * k, p.num.2 * k), (p.den.1 * k, p.den.2 * k),
    fun he => p.den_ne (Nat.mul_right_cancel hk he)⟩

private theorem scaleFraction_class (p : FractionCodes) (k : Nat) (hk : 0 < k) :
    ratClassOfCodes.{u} (scaleFraction p k hk) = ratClassOfCodes.{u} p := by
  apply (ratClassOfCodes_eq_iff_products _ _).mpr
  apply congrArg intClassOfCodes
  apply Prod.ext <;> simp [scaleFraction, mulIntCodes, Nat.mul_comm, Nat.mul_left_comm]

private theorem scaleFraction_inj (p : FractionCodes) (hpos : p.den.2 < p.den.1)
    {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (he : ratPairOfCodes.{u} (scaleFraction p k hk) = ratPairOfCodes.{u} (scaleFraction p l hl)) :
    k = l := by
  have hden := (ZFSet.pair_injective he).2
  have hEq := (TA_PRO_00038_natEncode_class_eq_iff.{u}
    (p.den.1 * k) (p.den.2 * k) (p.den.1 * l) (p.den.2 * l)).mp hden
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hpos)
  have hdpos : 0 < d := by omega
  rw [hd, Nat.add_mul, Nat.add_mul] at hEq
  exact Nat.mul_left_cancel hdpos (by omega)

private theorem orderedPair_not_mem_rationals (a b : ZFSet.{u}) :
    ZFSet.pair a b ∉ rationalsTA := by
  intro h
  obtain ⟨p, hp⟩ := exists_fractionCodes_of_mem h
  let q := normalizeDenominator p
  have hpos : q.den.2 < q.den.1 := normalizeDenominator_pos p
  have hq : ratClassOfCodes.{u} q = ZFSet.pair a b :=
    (normalizeDenominator_class p).trans hp.symm
  have hc (k : Nat) (hk : 0 < k) :
      ratPairOfCodes.{u} (scaleFraction q k hk) ∈ ZFSet.pair a b := by
    rw [← hq, ← scaleFraction_class q k hk]
    exact ratPairOfCodes_mem_self _
  let x := ratPairOfCodes.{u} (scaleFraction q 1 (by decide))
  let y := ratPairOfCodes.{u} (scaleFraction q 2 (by decide))
  let z := ratPairOfCodes.{u} (scaleFraction q 3 (by decide))
  have hxy : x ≠ y := fun he => by
    have hc := scaleFraction_inj q hpos (k := 1) (l := 2) (by decide) (by decide) he
    omega
  have hxz : x ≠ z := fun he => by
    have hc := scaleFraction_inj q hpos (k := 1) (l := 3) (by decide) (by decide) he
    omega
  have hyz : y ≠ z := fun he => by
    have hc := scaleFraction_inj q hpos (k := 2) (l := 3) (by decide) (by decide) he
    omega
  have hx : x ∈ ZFSet.pair a b := hc 1 (by decide)
  have hy : y ∈ ZFSet.pair a b := hc 2 (by decide)
  have hz : z ∈ ZFSet.pair a b := hc 3 (by decide)
  change x ∈ ({({a} : ZFSet.{u}), ({a, b} : ZFSet.{u})} : ZFSet.{u}) at hx
  change y ∈ ({({a} : ZFSet.{u}), ({a, b} : ZFSet.{u})} : ZFSet.{u}) at hy
  change z ∈ ({({a} : ZFSet.{u}), ({a, b} : ZFSet.{u})} : ZFSet.{u}) at hz
  rcases ZFSet.mem_pair.mp hx with hx | hx <;>
    rcases ZFSet.mem_pair.mp hy with hy | hy <;>
    rcases ZFSet.mem_pair.mp hz with hz | hz
  all_goals first
    | exact hxy (hx.trans hy.symm)
    | exact hxz (hx.trans hz.symm)
    | exact hyz (hy.trans hz.symm)

/-- El racional tiene un representante como miembro. Su sección solo
    contiene clases racionales, que tienen más de dos representantes. -/
theorem rational_ne_rationalSection {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    q ≠ rationalSection q := by
  obtain ⟨p, hqp⟩ := exists_fractionCodes_of_mem hq
  intro he
  have hp : ratPairOfCodes.{u} p ∈ rationalSection q := by
    rw [← he, hqp]
    exact ratPairOfCodes_mem_self p
  exact orderedPair_not_mem_rationals _ _ (TA_DEF_00081_mem_rationalSection_iff.mp hp).1

end TratadoAnalisis.Dedekind.Chapter05RationalSection
