import TratadoAnalisis.Cauchy.Equivalence

/-!
# Clases de Cauchy y suma inducida (§§9.4–9.5)

El cociente es un conjunto de clases completas. Se construye por separación
en el conjunto potencia de `cauchySequences`, como en la Definición 0.5.7.
La suma se obtiene tomando la unión del conjunto unitario de resultados
posibles, cuya unicidad sigue de la congruencia en ambos representantes.
-/

namespace TratadoAnalisis.Cauchy

universe u

open CauchySequences

/-- Clase de todos los representantes equivalentes a `a` (§9.4.3). -/
def cauchyClass (a : RationalCauchySequence.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun b => ∃ hb : b ∈ cauchySequences, CauchyEquivalent ⟨b, hb⟩ a)
    cauchySequences

theorem mem_cauchyClass_iff {a b : RationalCauchySequence.{u}} :
    b.val ∈ cauchyClass a ↔ CauchyEquivalent b a := by
  constructor
  · intro h
    obtain ⟨_, hb, hba⟩ := ZFSet.mem_sep.mp h
    exact hba
  · intro h
    exact ZFSet.mem_sep.mpr ⟨b.property, b.property, h⟩

/-- Conjunto de los reales de Cauchy, con la representación de §9.4.2. -/
def cauchyQuotientTA : ZFSet.{u} :=
  ZFSet.sep (fun C => ∃ a : RationalCauchySequence.{u}, C = cauchyClass a)
    (ZFSet.powerset cauchySequences)

theorem mem_cauchyQuotientTA_iff {C : ZFSet.{u}} :
    C ∈ cauchyQuotientTA ↔ ∃ a : RationalCauchySequence.{u}, C = cauchyClass a := by
  constructor
  · intro h
    exact (ZFSet.mem_sep.mp h).2
  · rintro ⟨a, rfl⟩
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ?_, a, rfl⟩
    intro b hb
    exact (ZFSet.mem_sep.mp hb).1

/-- Elementos del conjunto cociente de Cauchy. -/
abbrev CauchyQuotient := {C : ZFSet.{u} // C ∈ cauchyQuotientTA}

/-- Proyección canónica de una sucesión a su clase. -/
def CauchyQuotient.ofSequence (a : RationalCauchySequence.{u}) : CauchyQuotient.{u} :=
  ⟨cauchyClass a, mem_cauchyQuotientTA_iff.mpr ⟨a, rfl⟩⟩

theorem CauchyQuotient.ofSequence_surjective :
    Function.Surjective (ofSequence : RationalCauchySequence.{u} → CauchyQuotient.{u}) := by
  intro C
  obtain ⟨a, ha⟩ := mem_cauchyQuotientTA_iff.mp C.property
  exact ⟨a, Subtype.ext ha.symm⟩

/-- Criterio de igualdad de clases de §9.4.4. -/
theorem CauchyQuotient.ofSequence_eq_iff {a b : RationalCauchySequence.{u}} :
    ofSequence a = ofSequence b ↔ CauchyEquivalent a b := by
  have eqv := cauchyEquivalent_equivalence.{u}
  constructor
  · intro h
    have hClasses : cauchyClass a = cauchyClass b := congrArg Subtype.val h
    have ha : a.val ∈ cauchyClass a := mem_cauchyClass_iff.mpr (eqv.refl a)
    rw [hClasses] at ha
    exact mem_cauchyClass_iff.mp ha
  · intro hab
    apply Subtype.ext
    change cauchyClass a = cauchyClass b
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hxC : x ∈ cauchySequences := (ZFSet.mem_sep.mp hx).1
      have hxa := (mem_cauchyClass_iff (b := ⟨x, hxC⟩)).mp hx
      exact (mem_cauchyClass_iff (b := ⟨x, hxC⟩)).mpr (eqv.trans hxa hab)
    · intro hx
      have hxC : x ∈ cauchySequences := (ZFSet.mem_sep.mp hx).1
      have hxb := (mem_cauchyClass_iff (b := ⟨x, hxC⟩)).mp hx
      exact (mem_cauchyClass_iff (b := ⟨x, hxC⟩)).mpr (eqv.trans hxb (eqv.symm hab))

namespace CauchyQuotient

private def addOutputs (x y : CauchyQuotient.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b : RationalCauchySequence.{u},
    ofSequence a = x ∧ ofSequence b = y ∧ z = (ofSequence (a.add b)).val)
    cauchyQuotientTA

private theorem addOutputs_eq_singleton (a b : RationalCauchySequence.{u}) :
    addOutputs (ofSequence a) (ofSequence b) = {(ofSequence (a.add b)).val} := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, a', b', ha', hb', rfl⟩ := ZFSet.mem_sep.mp hz
    have h := cauchyEquivalent_add_congr (ofSequence_eq_iff.mp ha') (ofSequence_eq_iff.mp hb')
    exact ZFSet.mem_singleton.mpr (congrArg Subtype.val (ofSequence_eq_iff.mpr h))
  · intro hz
    obtain rfl := ZFSet.mem_singleton.mp hz
    exact ZFSet.mem_sep.mpr ⟨(ofSequence (a.add b)).property, a, b, rfl, rfl, rfl⟩

private theorem addValue_ofSequence (a b : RationalCauchySequence.{u}) :
    (addOutputs (ofSequence a) (ofSequence b)).sUnion = (ofSequence (a.add b)).val := by
  rw [addOutputs_eq_singleton, ZFSet.sUnion_singleton]

/-- Suma inducida en las clases de Cauchy (§9.5.4). -/
def add (x y : CauchyQuotient.{u}) : CauchyQuotient.{u} :=
  ⟨(addOutputs x y).sUnion, by
    obtain ⟨a, rfl⟩ := ofSequence_surjective x
    obtain ⟨b, rfl⟩ := ofSequence_surjective y
    rw [addValue_ofSequence]
    exact (ofSequence (a.add b)).property⟩

/-- Sumar las clases de dos representantes da la clase de su suma puntual. -/
theorem add_ofSequence (a b : RationalCauchySequence.{u}) :
    (ofSequence a).add (ofSequence b) = ofSequence (a.add b) :=
  Subtype.ext (addValue_ofSequence a b)

private def mulOutputs (x y : CauchyQuotient.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a b : RationalCauchySequence.{u},
    ofSequence a = x ∧ ofSequence b = y ∧ z = (ofSequence (a.mul b)).val)
    cauchyQuotientTA

private theorem mulOutputs_eq_singleton (a b : RationalCauchySequence.{u}) :
    mulOutputs (ofSequence a) (ofSequence b) = {(ofSequence (a.mul b)).val} := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, a', b', ha', hb', rfl⟩ := ZFSet.mem_sep.mp hz
    have h := cauchyEquivalent_mul_congr (ofSequence_eq_iff.mp ha') (ofSequence_eq_iff.mp hb')
    exact ZFSet.mem_singleton.mpr (congrArg Subtype.val (ofSequence_eq_iff.mpr h))
  · intro hz
    obtain rfl := ZFSet.mem_singleton.mp hz
    exact ZFSet.mem_sep.mpr ⟨(ofSequence (a.mul b)).property, a, b, rfl, rfl, rfl⟩

private theorem mulValue_ofSequence (a b : RationalCauchySequence.{u}) :
    (mulOutputs (ofSequence a) (ofSequence b)).sUnion = (ofSequence (a.mul b)).val := by
  rw [mulOutputs_eq_singleton, ZFSet.sUnion_singleton]

/-- Producto inducido en las clases de Cauchy (§9.5.4). -/
def mul (x y : CauchyQuotient.{u}) : CauchyQuotient.{u} :=
  ⟨(mulOutputs x y).sUnion, by
    obtain ⟨a, rfl⟩ := ofSequence_surjective x
    obtain ⟨b, rfl⟩ := ofSequence_surjective y
    rw [mulValue_ofSequence]
    exact (ofSequence (a.mul b)).property⟩

/-- Multiplicar dos clases da la clase del producto puntual de sus representantes. -/
theorem mul_ofSequence (a b : RationalCauchySequence.{u}) :
    (ofSequence a).mul (ofSequence b) = ofSequence (a.mul b) :=
  Subtype.ext (mulValue_ofSequence a b)

/-! ## Cero, unidad, opuesto y sustracción -/

open SequenceOperations RationalConvergence
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.Signs
open Rationals.Multiplicative

/-- Clase de la sucesión constante de valor cero (§9.6.1). -/
def zero : CauchyQuotient.{u} :=
  ofSequence (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA)

/-- Clase de la sucesión constante de valor uno (§9.6.1). -/
def one : CauchyQuotient.{u} :=
  ofSequence (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA)

private def negOutputs (x : CauchyQuotient.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a : RationalCauchySequence.{u},
    ofSequence a = x ∧ z = (ofSequence a.neg).val) cauchyQuotientTA

private theorem negOutputs_eq_singleton (a : RationalCauchySequence.{u}) :
    negOutputs (ofSequence a) = {(ofSequence a.neg).val} := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, b, hb, rfl⟩ := ZFSet.mem_sep.mp hz
    have h := cauchyEquivalent_neg_congr (ofSequence_eq_iff.mp hb)
    exact ZFSet.mem_singleton.mpr (congrArg Subtype.val (ofSequence_eq_iff.mpr h))
  · intro hz
    obtain rfl := ZFSet.mem_singleton.mp hz
    exact ZFSet.mem_sep.mpr ⟨(ofSequence a.neg).property, a, rfl, rfl⟩

private theorem negValue_ofSequence (a : RationalCauchySequence.{u}) :
    (negOutputs (ofSequence a)).sUnion = (ofSequence a.neg).val := by
  rw [negOutputs_eq_singleton, ZFSet.sUnion_singleton]

/-- Opuesto inducido en las clases de Cauchy (§9.6.4). -/
def neg (x : CauchyQuotient.{u}) : CauchyQuotient.{u} :=
  ⟨(negOutputs x).sUnion, by
    obtain ⟨a, rfl⟩ := ofSequence_surjective x
    rw [negValue_ofSequence]
    exact (ofSequence a.neg).property⟩

theorem neg_ofSequence (a : RationalCauchySequence.{u}) :
    (ofSequence a).neg = ofSequence a.neg :=
  Subtype.ext (negValue_ofSequence a)

/-- La sustracción es la suma con el opuesto (§9.6.5). -/
def sub (x y : CauchyQuotient.{u}) : CauchyQuotient.{u} :=
  x.add y.neg

theorem sub_ofSequence (a b : RationalCauchySequence.{u}) :
    (ofSequence a).sub (ofSequence b) = ofSequence (a.sub b) := by
  simp only [sub, neg_ofSequence, add_ofSequence, RationalCauchySequence.sub]

/-- El cero y la unidad de Cauchy son distintos (§9.6.7). -/
theorem zero_ne_one : (zero : CauchyQuotient.{u}) ≠ one := by
  intro h
  change ofSequence (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA) =
    ofSequence (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA) at h
  have hconv := ofSequence_eq_iff.mp h
  change RationalConverges
    (seqSub (constantSequence ratZero) (constantSequence ratOne)) ratZero at hconv
  obtain ⟨r, hrQ, hr⟩ := ratSub_exists ratZero_mem_rationalsTA ratOne_mem_rationalsTA
  rw [constant_sub ratZero_mem_rationalsTA ratOne_mem_rationalsTA hrQ hr] at hconv
  have hr0 := TA_THM_00058_rational_limit_unique (TA_PRO_00112_constant_converges hrQ) hconv
  have hadd := ratSub_add_cancel ratZero_mem_rationalsTA ratOne_mem_rationalsTA hr
  rw [hr0] at hadd
  exact TA_PRO_00059_ratZero_ne_one (ratAdd_zero_left ratOne_mem_rationalsTA hadd)

end CauchyQuotient
end TratadoAnalisis.Cauchy
