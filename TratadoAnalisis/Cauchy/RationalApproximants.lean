import TratadoAnalisis.Cauchy.InternalCauchy
import TratadoAnalisis.Cauchy.RationalEnumeration

/-!
# Aproximantes racionales canónicos de clases de Cauchy (§10.2.7–§10.2.9)

La aproximación local prueba que hay un índice admisible. La salida se
determina por el menor índice, y sus grafos se forman por separación.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Integers.Operations Integers.Order
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Rationals.Construction Rationals.Additive Rationals.Algebra Rationals.Signs
open Rationals.OrderDefinition Rationals.TotalOrder Rationals.NoSupremumSqrtTwo
open Rationals.Trichotomy Rationals.StrictOrder Rationals.AbsoluteValue
open RationalSequences SequenceOperations RationalConvergence RationalDistance CauchySequences

/-- Cota del error de un aproximante racional, medida dentro del cuerpo. -/
def RationalApproximationWithin (x e : CauchyQuotient.{u})
    (q : ZFSet.{u}) (hq : q ∈ rationalsTA) : Prop :=
  ∃ a : CauchyQuotient.{u}, (x.sub (rationalEmbedding q hq)).IsAbsoluteValue a ∧ a.lt e

private theorem margin_of_abs_tail (z : RationalCauchySequence.{u})
    {d e N : ZFSet.{u}} (hd : d ∈ rationalsTA) (h0d : RatLT ratZero d)
    (he : e ∈ rationalsTA) (hdouble : RatAdd d d e) (hN : N ∈ omegaTA)
    (ht : ∀ n, n ∈ omegaTA → NatLETA N n → ∀ t, SequenceValue z.val n t →
      ∃ r, RatAbs t r ∧ RatLT r d) :
    EventualStrictMargin z (RationalCauchySequence.constant e he) := by
  refine ⟨d, hd, h0d, N, hN, ?_⟩
  intro n hn hNn t y s hv hy hs
  have ey := (constantSequence_value_iff he hn).mp hy
  subst y
  obtain ⟨r, hr, hrd⟩ := ht n hn hNn t hv
  have htQ := (ratAbs_mem hr).1
  have hrQ := (ratAbs_mem hr).2
  obtain ⟨_, _, _, _, htr, _⟩ := hr
  have htd := ratLE_lt_trans htQ hrQ hd htr hrd
  exact ratLT_add_right_local htQ hd hd htd hs hdouble

private theorem neg_abs_tail (z : RationalCauchySequence.{u})
    {d N : ZFSet.{u}}
    (ht : ∀ n, n ∈ omegaTA → NatLETA N n → ∀ t, SequenceValue z.val n t →
      ∃ r, RatAbs t r ∧ RatLT r d) :
    ∀ n, n ∈ omegaTA → NatLETA N n → ∀ t, SequenceValue z.neg.val n t →
      ∃ r, RatAbs t r ∧ RatLT r d := by
  intro n hn hNn nt hnt
  have hz := cauchySequences_subset z.property
  obtain ⟨t, ⟨htQ, hv⟩, _⟩ := sequenceValue_exists_unique hz hn
  have hntQ := sequenceValue_mem (seqNeg_mem hz) hnt
  have hneg := (seqNeg_value_iff hz hn hv hntQ).mp hnt
  obtain ⟨r, hr, hrd⟩ := ht n hn hNn t hv
  obtain ⟨s, hs, _⟩ := ratAbs_exists_unique hntQ
  have es := ratAbs_neg hneg hr hs
  exact ⟨r, es ▸ hs, hrd⟩

/-- Una cota racional uniforme para una cola da una cota estricta en el cociente. -/
theorem rationalApproximationWithin_of_tail (em : ∀ p : Prop, p ∨ ¬p)
    (a : RationalCauchySequence.{u}) {q d e N : ZFSet.{u}}
    (hq : q ∈ rationalsTA) (hd : d ∈ rationalsTA) (he : e ∈ rationalsTA)
    (h0d : RatLT ratZero d) (hdouble : RatAdd d d e) (hN : N ∈ omegaTA)
    (htail : ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ v : ZFSet.{u}, SequenceValue a.val n v → WithinDistance v q d) :
    RationalApproximationWithin (CauchyQuotient.ofSequence a) (rationalEmbedding e he) q hq := by
  have ha := cauchySequences_subset a.property
  let c := RationalCauchySequence.constant q hq
  let z := a.sub c
  have hzTail : ∀ n, n ∈ omegaTA → NatLETA N n → ∀ t, SequenceValue z.val n t →
      ∃ r, RatAbs t r ∧ RatLT r d := by
    intro n hn hNn t ht
    obtain ⟨v, ⟨hvQ, hv⟩, _⟩ := sequenceValue_exists_unique ha hn
    have hcVal := (constantSequence_value_iff hq hn).mpr rfl
    have htQ := sequenceValue_mem (seqSub_mem ha (constantSequence_mem hq)) ht
    have hsub := (seqSub_value_iff ha (constantSequence_mem hq) hn hv hcVal htQ).mp ht
    have hclose := htail n hn hNn v hv
    obtain ⟨w, r, hw, hr, hrd⟩ := withinDistance_iff_absolute.mp hclose
    have ew := RatSub_unique hvQ hq hw hsub
    subst w
    exact ⟨r, hr, hrd⟩
  have hp := CauchyQuotient.ofSequence_lt_of_eventualStrictMargin
    (margin_of_abs_tail z hd h0d he hdouble hN hzTail)
  have hn := CauchyQuotient.ofSequence_lt_of_eventualStrictMargin
    (margin_of_abs_tail z.neg hd h0d he hdouble hN (neg_abs_tail z hzTail))
  have hdiff : (CauchyQuotient.ofSequence a).sub (rationalEmbedding q hq) = CauchyQuotient.ofSequence z :=
    CauchyQuotient.sub_ofSequence a c
  obtain ⟨r, hr, _⟩ := CauchyQuotient.absoluteValue_exists_unique em
    ((CauchyQuotient.ofSequence a).sub (rationalEmbedding q hq))
  refine ⟨r, hr, ?_⟩
  have hAbsZ : (CauchyQuotient.ofSequence z).IsAbsoluteValue r := hdiff ▸ hr
  rcases hAbsZ.1 with er | er
  · exact er.symm ▸ hp
  · have hneg : (CauchyQuotient.ofSequence z).neg.lt (rationalEmbedding e he) := by
      rw [CauchyQuotient.neg_ofSequence]
      exact hn
    exact er.symm ▸ hneg

/-- Una clase admite un aproximante dentro de toda escala racional positiva (§10.2.7). -/
theorem rational_approximation_exists (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) (e : ZFSet.{u}) (he : e ∈ rationalsTA) (h0e : RatLT ratZero e) :
    ∃ (q : ZFSet.{u}) (hq : q ∈ rationalsTA), RationalApproximationWithin x (rationalEmbedding e he) q hq := by
  obtain ⟨a, rfl⟩ := CauchyQuotient.ofSequence_surjective x
  have hca := TA_DEF_00111_mem_cauchySequences_iff.mp a.property
  have ha := hca.1
  obtain ⟨d, hd, h0d, hdouble⟩ := positive_half he h0e
  obtain ⟨N, hN, htail⟩ := hca.2 d hd h0d
  obtain ⟨q, ⟨hq, hqVal⟩, _⟩ := sequenceValue_exists_unique ha hN
  exact ⟨q, hq, rationalApproximationWithin_of_tail em a hq hd he h0d hdouble hN
    (fun n hn hNn v hv => htail n N hn hN hNn (natLE_refl_local hN) v q hv hqVal)⟩

/-- El racional en el índice k satisface la cota de aproximación. -/
def RationalApproximationIndex (x e : CauchyQuotient.{u}) (k : Nat) : Prop :=
  RationalApproximationWithin x e (rationalEnumeration k) (rationalEnumeration_mem k)

/-- Minimalidad respecto de la enumeración fija, que puede repetir valores. -/
def IsLeastApproximationIndex (x e : CauchyQuotient.{u}) (k : Nat) : Prop :=
  RationalApproximationIndex x e k ∧
    ∀ l : Nat, RationalApproximationIndex x e l → k ≤ l

private theorem least_approximation_index (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃ k : Nat, IsLeastApproximationIndex x (rationalEmbedding e he) k := by
  obtain ⟨q, hq, hclose⟩ := rational_approximation_exists em x e he hpos
  obtain ⟨k, hk⟩ := rationalEnumeration_surjective hq
  have hgood : RationalApproximationIndex x (rationalEmbedding e he) k := by
    let r : {p : ZFSet.{u} // p ∈ rationalsTA} := ⟨rationalEnumeration k, rationalEnumeration_mem k⟩
    have hr : r = ⟨q, hq⟩ := Subtype.ext hk
    change RationalApproximationWithin x (rationalEmbedding e he) r.val r.property
    rw [hr]
    exact hclose
  let P (N : ZFSet.{u}) :=
    ∃ l : Nat, N = natEncode l ∧ RationalApproximationIndex x (rationalEmbedding e he) l
  obtain ⟨N, _, ⟨l, rfl, hl⟩, hmin⟩ := least_natural_index em P
    ⟨natEncode k, natEncode_mem_omegaTA k, k, rfl, hgood⟩
  refine ⟨l, hl, ?_⟩
  intro j hj
  exact (NatLETA_natEncode_iff l j).mp
    (hmin (natEncode j) (natEncode_mem_omegaTA j) ⟨j, rfl, hj⟩)

private def IsSelectedRational (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) (q : ZFSet.{u}) : Prop :=
  (RatLT ratZero e ∧ ∃ k : Nat, IsLeastApproximationIndex x (rationalEmbedding e he) k ∧
    q = rationalEnumeration k) ∨
  (RatLE e ratZero ∧ q = ratZero)

private theorem positive_not_nonpositive {e : ZFSet.{u}} (he : e ∈ rationalsTA)
    (hpos : RatLT ratZero e) (hnonpos : RatLE e ratZero) : False :=
  hpos.2 (ratLE_antisymm ratZero_mem_rationalsTA he hpos.1 hnonpos)

private theorem selectedRational_unique {x : CauchyQuotient.{u}} {e q r : ZFSet.{u}}
    {he : e ∈ rationalsTA} (hq : IsSelectedRational x he q)
    (hr : IsSelectedRational x he r) : q = r := by
  rcases hq with ⟨hpos, k, hk, rfl⟩ | ⟨hnonpos, rfl⟩
  · rcases hr with ⟨_, l, hl, rfl⟩ | ⟨hnonpos, _⟩
    · exact congrArg rationalEnumeration (Nat.le_antisymm (hk.2 l hl.1) (hl.2 k hk.1))
    · exact (positive_not_nonpositive he hpos hnonpos).elim
  · rcases hr with ⟨hpos, _, _, _⟩ | ⟨_, rfl⟩
    · exact (positive_not_nonpositive he hpos hnonpos).elim
    · rfl

private theorem selectedRational_exists (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u})
    {e : ZFSet.{u}} (he : e ∈ rationalsTA) :
    ∃ q : ZFSet.{u}, q ∈ rationalsTA ∧ IsSelectedRational x he q := by
  rcases TA_PRO_00172_rational_trichotomy ratZero_mem_rationalsTA he with hpos | rfl | hneg
  · obtain ⟨k, hk⟩ := least_approximation_index em x he hpos
    exact ⟨rationalEnumeration k, rationalEnumeration_mem k, Or.inl ⟨hpos, k, hk, rfl⟩⟩
  · exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inr ⟨ratLE_refl ratZero_mem_rationalsTA, rfl⟩⟩
  · exact ⟨ratZero, ratZero_mem_rationalsTA, Or.inr ⟨hneg.1, rfl⟩⟩

private def selectedRationalValue (x : CauchyQuotient.{u}) {e : ZFSet.{u}}
    (he : e ∈ rationalsTA) : ZFSet.{u} :=
  (ZFSet.sep (IsSelectedRational x he) rationalsTA).sUnion

private theorem selectedRationalValue_eq {x : CauchyQuotient.{u}} {e q : ZFSet.{u}}
    {he : e ∈ rationalsTA} (hq : q ∈ rationalsTA) (h : IsSelectedRational x he q) :
    selectedRationalValue x he = q := by
  have hset : ZFSet.sep (IsSelectedRational x he) rationalsTA = {q} := by
    apply ZFSet.ext
    intro r
    constructor
    · intro hr
      exact ZFSet.mem_singleton.mpr (selectedRational_unique (ZFSet.mem_sep.mp hr).2 h)
    · intro hr
      obtain rfl := ZFSet.mem_singleton.mp hr
      exact ZFSet.mem_sep.mpr ⟨hq, h⟩
  unfold selectedRationalValue
  rw [hset, ZFSet.sUnion_singleton]

/-- Selector canónico por separación y unión de un conjunto unitario (§10.2.8). -/
def rationalApproximation (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u})
    {e : ZFSet.{u}} (he : e ∈ rationalsTA) : {q : ZFSet.{u} // q ∈ rationalsTA} :=
  ⟨selectedRationalValue x he, by
    obtain ⟨q, hq, h⟩ := selectedRational_exists em x he
    rw [selectedRationalValue_eq hq h]
    exact hq⟩

theorem rationalApproximation_at_least_index (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    ∃ k : Nat, IsLeastApproximationIndex x (rationalEmbedding e he) k ∧
      rationalApproximation em x he = ⟨rationalEnumeration k, rationalEnumeration_mem k⟩ := by
  obtain ⟨k, hk⟩ := least_approximation_index em x he hpos
  exact ⟨k, hk, Subtype.ext
    (selectedRationalValue_eq (rationalEnumeration_mem k) (Or.inl ⟨hpos, k, hk, rfl⟩))⟩

theorem rationalApproximation_of_nonpositive (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e : ZFSet.{u}} (he : e ∈ rationalsTA) (h : RatLE e ratZero) :
    (rationalApproximation em x he).val = ratZero :=
  selectedRationalValue_eq ratZero_mem_rationalsTA (Or.inr ⟨h, rfl⟩)

/-- La salida del selector satisface la cota para una tolerancia positiva. -/
theorem rationalApproximation_correct (em : ∀ p : Prop, p ∨ ¬p) (x : CauchyQuotient.{u})
    {e : ZFSet.{u}} (he : e ∈ rationalsTA) (hpos : RatLT ratZero e) :
    RationalApproximationWithin x (rationalEmbedding e he)
      (rationalApproximation em x he).val (rationalApproximation em x he).property := by
  obtain ⟨k, hk, h⟩ := rationalApproximation_at_least_index em x he hpos
  rw [h]
  exact hk.1

/-- Grafo conjuntista del selector sobre el producto del cuerpo por los racionales. -/
def rationalApproximationGraph (em : ∀ p : Prop, p ∨ ¬p) : ZFSet.{u} :=
  relationGraph (cartesianProductFoundational cauchyQuotientTA rationalsTA) rationalsTA
    (fun p q => ∃ (x : CauchyQuotient.{u}) (e : ZFSet.{u}) (he : e ∈ rationalsTA),
      p = ZFSet.pair x.val e ∧ q = (rationalApproximation em x he).val)

theorem mem_rationalApproximationGraph_iff (em : ∀ p : Prop, p ∨ ¬p)
    (x : CauchyQuotient.{u}) {e q : ZFSet.{u}} (he : e ∈ rationalsTA) :
    ZFSet.pair (ZFSet.pair x.val e) q ∈ rationalApproximationGraph em ↔
      q = (rationalApproximation em x he).val := by
  constructor
  · intro h
    obtain ⟨_, _, y, e', he', hp, hq⟩ := mem_relationGraph_iff.mp h
    obtain ⟨hx, rfl⟩ := ZFSet.pair_injective hp
    have hxy : x = y := Subtype.ext hx
    subst y
    exact hq
  · rintro rfl
    exact mem_relationGraph_iff.mpr
      ⟨mem_cartesianProductFoundational.mpr ⟨x.property, he⟩,
        (rationalApproximation em x he).property, x, e, he, rfl, rfl⟩

theorem rationalApproximationGraph_isFunc (em : ∀ p : Prop, p ∨ ¬p) :
    IsFuncFoundational (cartesianProductFoundational cauchyQuotientTA rationalsTA) rationalsTA
      (rationalApproximationGraph em : ZFSet.{u}) := by
  apply relationGraph_isFunc
  intro p hp
  obtain ⟨x, hx, e, he, rfl⟩ := mem_cartesianProductFoundational_iff.mp hp
  let a : CauchyQuotient.{u} := ⟨x, hx⟩
  let q := rationalApproximation em a he
  refine ⟨q.val, ⟨q.property, a, e, he, rfl, rfl⟩, ?_⟩
  intro r hr
  exact (mem_rationalApproximationGraph_iff em a he).mp (mem_relationGraph_iff.mpr ⟨hp, hr⟩)

private def RationalApproximationSequenceRelation (em : ∀ p : Prop, p ∨ ¬p)
    (s t n q : ZFSet.{u}) : Prop :=
  ∃ (x : CauchyQuotient.{u}) (e : ZFSet.{u}) (he : e ∈ rationalsTA),
    CauchyRealSequenceValue s n x.val ∧ SequenceValue t n e ∧
      q = (rationalApproximation em x he).val

/-- Sucesión racional que aplica el mismo selector a los pares de valores (§10.2.9). -/
def rationalApproximationSequence (em : ∀ p : Prop, p ∨ ¬p) (s t : ZFSet.{u}) : ZFSet.{u} :=
  functionOfRelation omegaTA rationalsTA (RationalApproximationSequenceRelation em s t)

theorem rationalApproximationSequence_mem (em : ∀ p : Prop, p ∨ ¬p)
    {s t : ZFSet.{u}} (hs : s ∈ cauchyRealSequences) (ht : t ∈ rationalSequences) :
    rationalApproximationSequence em s t ∈ rationalSequences := by
  apply functionOfRelation_mem
  intro n hn
  obtain ⟨x, ⟨hx, hv⟩, _⟩ := cauchyRealSequenceValue_exists_unique hs hn
  obtain ⟨e, ⟨he, hw⟩, _⟩ := sequenceValue_exists_unique ht hn
  let a : CauchyQuotient.{u} := ⟨x, hx⟩
  let q := rationalApproximation em a he
  refine ⟨q.val, ⟨q.property, a, e, he, hv, hw, rfl⟩, ?_⟩
  rintro _ ⟨_, b, f, hf, hb, hfv, rfl⟩
  have hab : b = a := Subtype.ext (cauchyRealSequenceValue_unique hs hn hb hv)
  have hfe := sequenceValue_unique ht hn hfv hw
  subst b
  subst f
  rfl

theorem rationalApproximationSequence_value (em : ∀ p : Prop, p ∨ ¬p)
    {s t n e : ZFSet.{u}} (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}}
    (hx : CauchyRealSequenceValue s n x.val) (h : SequenceValue t n e) (he : e ∈ rationalsTA) :
    SequenceValue (rationalApproximationSequence em s t) n (rationalApproximation em x he).val :=
  functionOfRelation_value_iff.mpr
    ⟨hn, (rationalApproximation em x he).property, x, e, he, hx, h, rfl⟩

theorem rationalApproximationSequence_correct (em : ∀ p : Prop, p ∨ ¬p)
    {s t n e q : ZFSet.{u}} (hs : s ∈ cauchyRealSequences) (ht : t ∈ rationalSequences)
    (hn : n ∈ omegaTA) {x : CauchyQuotient.{u}} (hx : CauchyRealSequenceValue s n x.val)
    (hv : SequenceValue t n e) (hepos : RatLT ratZero e)
    (hq : SequenceValue (rationalApproximationSequence em s t) n q) :
    ∃ (he : e ∈ rationalsTA) (hq' : q ∈ rationalsTA),
      RationalApproximationWithin x (rationalEmbedding e he) q hq' := by
  have he := sequenceValue_mem ht hv
  have hqEq := sequenceValue_unique (rationalApproximationSequence_mem em hs ht) hn hq
    (rationalApproximationSequence_value em hn hx hv he)
  subst q
  exact ⟨he, (rationalApproximation em x he).property, rationalApproximation_correct em x he hepos⟩

end TratadoAnalisis.Cauchy
