import TratadoAnalisis.Cauchy.Quotient

/-!
# Anillo de Cauchy (§9.6)

Las igualdades de clases se reducen a igualdades de sucesiones. La
extensionalidad de las sucesiones reduce estas últimas a leyes racionales.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open RationalSequences SequenceOperations CauchySequences

private theorem pointwise_comm
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ∀ x y, x ∈ rationalsTA → y ∈ rationalsTA → ∃! z, z ∈ rationalsTA ∧ R x y z)
    (hcomm : ∀ x y r s, x ∈ rationalsTA → y ∈ rationalsTA → R x y r → R y x s → r = s)
    {a b : ZFSet.{u}} (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) :
    pointwiseBinary R a b = pointwiseBinary R b a := by
  have hab := pointwiseBinary_mem hR ha hb
  have hba := pointwiseBinary_mem hR hb ha
  apply (TA_PRO_00107_sequence_eq_iff_values hab hba).mpr
  intro n hn r s hr hs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  exact hcomm x y r s hxQ hyQ
    ((pointwiseBinary_value_iff ha hb hn hx hy (sequenceValue_mem hab hr)).mp hr)
    ((pointwiseBinary_value_iff hb ha hn hy hx (sequenceValue_mem hba hs)).mp hs)

private theorem pointwise_assoc
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ∀ x y, x ∈ rationalsTA → y ∈ rationalsTA → ∃! z, z ∈ rationalsTA ∧ R x y z)
    (hassoc : ∀ x y z xy r yz s, x ∈ rationalsTA → y ∈ rationalsTA → z ∈ rationalsTA →
      R x y xy → R xy z r → R y z yz → R x yz s → r = s)
    {a b c : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hc : c ∈ rationalSequences) :
    pointwiseBinary R (pointwiseBinary R a b) c = pointwiseBinary R a (pointwiseBinary R b c) := by
  have hab := pointwiseBinary_mem hR ha hb
  have hbc := pointwiseBinary_mem hR hb hc
  have hl := pointwiseBinary_mem hR hab hc
  have hr := pointwiseBinary_mem hR ha hbc
  apply (TA_PRO_00107_sequence_eq_iff_values hl hr).mpr
  intro n hn r s hvr hvs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  obtain ⟨z, ⟨hzQ, hz⟩, _⟩ := sequenceValue_exists_unique hc hn
  obtain ⟨xy, ⟨hxyQ, hxy⟩, _⟩ := sequenceValue_exists_unique hab hn
  obtain ⟨yz, ⟨hyzQ, hyz⟩, _⟩ := sequenceValue_exists_unique hbc hn
  exact hassoc x y z xy r yz s hxQ hyQ hzQ
    ((pointwiseBinary_value_iff ha hb hn hx hy hxyQ).mp hxy)
    ((pointwiseBinary_value_iff hab hc hn hxy hz (sequenceValue_mem hl hvr)).mp hvr)
    ((pointwiseBinary_value_iff hb hc hn hy hz hyzQ).mp hyz)
    ((pointwiseBinary_value_iff ha hbc hn hx hyz (sequenceValue_mem hr hvs)).mp hvs)

private theorem pointwise_right_identity
    {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ∀ x y, x ∈ rationalsTA → y ∈ rationalsTA → ∃! z, z ∈ rationalsTA ∧ R x y z)
    {c : ZFSet.{u}} (hc : c ∈ rationalsTA)
    (hunit : ∀ x r, x ∈ rationalsTA → R x c r → r = x)
    {a : ZFSet.{u}} (ha : a ∈ rationalSequences) : pointwiseBinary R a (constantSequence c) = a := by
  have hk := constantSequence_mem hc
  have hl := pointwiseBinary_mem hR ha hk
  apply (TA_PRO_00107_sequence_eq_iff_values hl ha).mpr
  intro n hn r s hr hs
  exact hunit s r (sequenceValue_mem ha hs)
    ((pointwiseBinary_value_iff ha hk hn hs ((constantSequence_value_iff hc hn).mpr rfl)
      (sequenceValue_mem hl hr)).mp hr)

private theorem seqAdd_comm {a b : ZFSet.{u}} (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) :
    seqAdd a b = seqAdd b a :=
  pointwise_comm ratAdd_exists_unique (fun _ _ _ _ hx hy hxy hyx => ratAdd_comm hx hy hxy hyx) ha hb

private theorem seqMul_comm {a b : ZFSet.{u}} (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) :
    seqMul a b = seqMul b a :=
  pointwise_comm ratMul_exists_unique (fun _ _ _ _ hx hy hxy hyx => ratMul_comm hx hy hxy hyx) ha hb

private theorem seqAdd_assoc {a b c : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hc : c ∈ rationalSequences) :
    seqAdd (seqAdd a b) c = seqAdd a (seqAdd b c) :=
  pointwise_assoc ratAdd_exists_unique
    (fun _ _ _ _ _ _ _ hx hy hz hxy hl hyz hr => ratAdd_assoc hx hy hz hxy hl hyz hr) ha hb hc

private theorem seqMul_assoc {a b c : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hc : c ∈ rationalSequences) :
    seqMul (seqMul a b) c = seqMul a (seqMul b c) :=
  pointwise_assoc ratMul_exists_unique
    (fun _ _ _ _ _ _ _ hx hy hz hxy hl hyz hr => ratMul_assoc hx hy hz hxy hl hyz hr) ha hb hc

private theorem seqAdd_zero {a : ZFSet.{u}} (ha : a ∈ rationalSequences) : seqAdd a (constantSequence ratZero) = a :=
  pointwise_right_identity ratAdd_exists_unique ratZero_mem_rationalsTA (fun _ _ hx h => ratAdd_zero_right hx h) ha

private theorem seqMul_one {a : ZFSet.{u}} (ha : a ∈ rationalSequences) : seqMul a (constantSequence ratOne) = a :=
  pointwise_right_identity ratMul_exists_unique ratOne_mem_rationalsTA (fun _ _ hx h => ratMul_one_right hx h) ha

private theorem seqAdd_neg {a : ZFSet.{u}} (ha : a ∈ rationalSequences) :
    seqAdd a (seqNeg a) = constantSequence ratZero := by
  have hn := seqNeg_mem ha
  have hl := seqAdd_mem ha hn
  apply (TA_PRO_00107_sequence_eq_iff_values hl (constantSequence_mem ratZero_mem_rationalsTA)).mpr
  intro n hnIdx r s hr hs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hnIdx
  obtain ⟨nx, ⟨hnxQ, hnx⟩, _⟩ := sequenceValue_exists_unique hn hnIdx
  have hneg := (seqNeg_value_iff ha hnIdx hx hnxQ).mp hnx
  have hadd := (seqAdd_value_iff ha hn hnIdx hx hnx (sequenceValue_mem hl hr)).mp hr
  exact (ratAdd_neg_right hxQ hneg hadd).trans ((constantSequence_value_iff ratZero_mem_rationalsTA hnIdx).mp hs).symm

private theorem seqMul_add {a b c : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hc : c ∈ rationalSequences) :
    seqMul a (seqAdd b c) = seqAdd (seqMul a b) (seqMul a c) := by
  have hbc := seqAdd_mem hb hc
  have hab := seqMul_mem ha hb
  have hac := seqMul_mem ha hc
  have hl := seqMul_mem ha hbc
  have hr := seqAdd_mem hab hac
  apply (TA_PRO_00107_sequence_eq_iff_values hl hr).mpr
  intro n hn r s hvr hvs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  obtain ⟨z, ⟨hzQ, hz⟩, _⟩ := sequenceValue_exists_unique hc hn
  obtain ⟨yz, ⟨hyzQ, hyz⟩, _⟩ := sequenceValue_exists_unique hbc hn
  obtain ⟨xy, ⟨hxyQ, hxy⟩, _⟩ := sequenceValue_exists_unique hab hn
  obtain ⟨xz, ⟨hxzQ, hxz⟩, _⟩ := sequenceValue_exists_unique hac hn
  exact ratMul_add_left hxQ hyQ hzQ
    ((seqAdd_value_iff hb hc hn hy hz hyzQ).mp hyz)
    ((seqMul_value_iff ha hbc hn hx hyz (sequenceValue_mem hl hvr)).mp hvr)
    ((seqMul_value_iff ha hb hn hx hy hxyQ).mp hxy)
    ((seqMul_value_iff ha hc hn hx hz hxzQ).mp hxz)
    ((seqAdd_value_iff hab hac hn hxy hxz (sequenceValue_mem hr hvs)).mp hvs)

private theorem seqMul_zero {a : ZFSet.{u}} (ha : a ∈ rationalSequences) :
    seqMul a (constantSequence ratZero) = constantSequence ratZero := by
  have hz := constantSequence_mem ratZero_mem_rationalsTA
  have hl := seqMul_mem ha hz
  apply (TA_PRO_00107_sequence_eq_iff_values hl hz).mpr
  intro n hn r s hr hs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  have hvz := (constantSequence_value_iff ratZero_mem_rationalsTA hn).mpr rfl
  have hmul := (seqMul_value_iff ha hz hn hx hvz (sequenceValue_mem hl hr)).mp hr
  have er := RatMul_unique hxQ ratZero_mem_rationalsTA hmul (Rationals.StrictOrder.ratMul_zero_right hxQ)
  exact er.trans ((constantSequence_value_iff ratZero_mem_rationalsTA hn).mp hs).symm

namespace CauchyQuotient

theorem add_assoc (x y z : CauchyQuotient.{u}) :
    (x.add y).add z = x.add (y.add z) := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  obtain ⟨c, rfl⟩ := ofSequence_surjective z
  simp only [add_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqAdd_assoc
    (cauchySequences_subset a.property) (cauchySequences_subset b.property)
    (cauchySequences_subset c.property)))

theorem add_comm (x y : CauchyQuotient.{u}) : x.add y = y.add x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  simp only [add_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqAdd_comm
    (cauchySequences_subset a.property) (cauchySequences_subset b.property)))

theorem add_zero (x : CauchyQuotient.{u}) : x.add zero = x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  simp only [zero, add_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqAdd_zero (cauchySequences_subset a.property)))

theorem zero_add (x : CauchyQuotient.{u}) : zero.add x = x :=
  (add_comm zero x).trans (add_zero x)

theorem add_neg (x : CauchyQuotient.{u}) : x.add x.neg = zero := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  simp only [zero, neg_ofSequence, add_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqAdd_neg (cauchySequences_subset a.property)))

theorem neg_add (x : CauchyQuotient.{u}) : x.neg.add x = zero :=
  (add_comm x.neg x).trans (add_neg x)

theorem mul_assoc (x y z : CauchyQuotient.{u}) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  obtain ⟨c, rfl⟩ := ofSequence_surjective z
  simp only [mul_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqMul_assoc
    (cauchySequences_subset a.property) (cauchySequences_subset b.property)
    (cauchySequences_subset c.property)))

theorem mul_comm (x y : CauchyQuotient.{u}) : x.mul y = y.mul x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  simp only [mul_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqMul_comm
    (cauchySequences_subset a.property) (cauchySequences_subset b.property)))

theorem mul_one (x : CauchyQuotient.{u}) : x.mul one = x := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  simp only [one, mul_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqMul_one (cauchySequences_subset a.property)))

theorem one_mul (x : CauchyQuotient.{u}) : one.mul x = x :=
  (mul_comm one x).trans (mul_one x)

theorem mul_zero (x : CauchyQuotient.{u}) : x.mul zero = zero := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  simp only [zero, mul_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqMul_zero (cauchySequences_subset a.property)))

theorem zero_mul (x : CauchyQuotient.{u}) : zero.mul x = zero :=
  (mul_comm zero x).trans (mul_zero x)

theorem mul_add (x y z : CauchyQuotient.{u}) :
    x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  obtain ⟨c, rfl⟩ := ofSequence_surjective z
  simp only [add_ofSequence, mul_ofSequence]
  exact congrArg ofSequence (Subtype.ext (seqMul_add
    (cauchySequences_subset a.property) (cauchySequences_subset b.property)
    (cauchySequences_subset c.property)))

theorem add_mul (x y z : CauchyQuotient.{u}) :
    (x.add y).mul z = (x.mul z).add (y.mul z) := by
  rw [mul_comm (x.add y) z, mul_add, mul_comm z x, mul_comm z y]

/-- Leyes explícitas de anillo conmutativo con identidad para las clases de Cauchy. -/
def CommutativeRingLaws : Prop :=
    ((∀ x y z : CauchyQuotient.{u}, (x.add y).add z = x.add (y.add z)) ∧
      (∀ x y : CauchyQuotient.{u}, x.add y = y.add x) ∧
      (∀ x : CauchyQuotient.{u}, x.add zero = x) ∧
      (∀ x : CauchyQuotient.{u}, zero.add x = x) ∧
      (∀ x : CauchyQuotient.{u}, x.add x.neg = zero) ∧
      (∀ x : CauchyQuotient.{u}, x.neg.add x = zero)) ∧
    ((∀ x y z : CauchyQuotient.{u}, (x.mul y).mul z = x.mul (y.mul z)) ∧
      (∀ x y : CauchyQuotient.{u}, x.mul y = y.mul x) ∧
      (∀ x : CauchyQuotient.{u}, x.mul one = x) ∧
      (∀ x : CauchyQuotient.{u}, one.mul x = x)) ∧
    (∀ x y z : CauchyQuotient.{u}, x.mul (y.add z) = (x.mul y).add (x.mul z)) ∧
    (∀ x y z : CauchyQuotient.{u}, (x.add y).mul z = (x.mul z).add (y.mul z))

/-- §9.6.6. Paquete explícito de anillo conmutativo con identidad. -/
theorem commutative_ring_package : CommutativeRingLaws.{u} :=
  ⟨⟨add_assoc, add_comm, add_zero, zero_add, add_neg, neg_add⟩,
    ⟨mul_assoc, mul_comm, mul_one, one_mul⟩, mul_add, add_mul⟩

end CauchyQuotient
end TratadoAnalisis.Cauchy
