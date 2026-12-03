import TratadoAnalisis.Cauchy.RationalEmbedding

/-!
# Cuerpo ordenado de Cauchy (§9.10)

La compatibilidad de las operaciones con el orden se prueba sobre representantes.
-/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.Recursion Integers.Order
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.Signs Rationals.OrderDefinition Rationals.TotalOrder Rationals.NoSupremumSqrtTwo
open Rationals.AbsoluteValue Rationals.Field Rationals.Division Rationals.PositiveProducts
open Rationals.StrictOrder
open RationalSequences SequenceOperations CauchySequences RationalConvergence RationalDistance
open BoundedSequences
open Foundations.RelationalFunctions

/-- La traslación por una tercera sucesión conserva exactamente la tolerancia. -/
private theorem asymptoticLE_add_right {a b c : RationalCauchySequence.{u}}
    (hab : AsymptoticLE a b) : AsymptoticLE (a.add c) (b.add c) := by
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have hc := cauchySequences_subset c.property
  intro e he hep
  obtain ⟨N, hN, htail⟩ := hab e he hep
  refine ⟨N, hN, ?_⟩
  intro n hn hNn p q s hp hq hs
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  obtain ⟨z, ⟨hzQ, hz⟩, _⟩ := sequenceValue_exists_unique hc hn
  have hpQ := sequenceValue_mem (seqAdd_mem ha hc) hp
  have hqQ := sequenceValue_mem (seqAdd_mem hb hc) hq
  have hxp := (seqAdd_value_iff ha hc hn hx hz hpQ).mp hp
  have hyq := (seqAdd_value_iff hb hc hn hy hz hqQ).mp hq
  obtain ⟨u, huQ, hu⟩ := ratAdd_exists hyQ he
  obtain ⟨t, _, ht⟩ := ratAdd_exists hzQ huQ
  have hxu := htail n hn hNn x y u hx hy hu
  have hpt := ratLT_add_left_local hxQ huQ hzQ hxu
    (ratAdd_comm_rel hxQ hzQ hxp) ht
  have hst := ratAdd_assoc hzQ hyQ he (ratAdd_comm_rel hyQ hzQ hyq) hs hu ht
  rw [← hst] at hpt
  exact hpt

private theorem small_nonpositive_factor {x y p eta e M sx s : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (heta : eta ∈ rationalsTA) (he : e ∈ rationalsTA)
    (hM : M ∈ rationalsTA) (h0M : RatLT ratZero M) (hetaM : RatMul eta M e)
    (hx0 : RatLE x ratZero) (hsx : RatAdd x eta sx) (h0sx : RatLT ratZero sx)
    (hyBound : ∀ r, RatAbs y r → RatLE r M)
    (hp : RatMul x y p) (hs : RatAdd p e s) : RatLT ratZero s := by
  obtain ⟨nx, hnxQ, hnx⟩ := ratNeg_exists hx
  obtain ⟨ax, hax, _⟩ := ratAbs_exists_unique hx
  have hAbsX : RatAbs x nx := (ratAbs_of_nonpositive hnx hax hx0) ▸ hax
  have hnxEta := (TA_LEM_00020_clause8_translate_iff hnxQ heta hx
    (ratAdd_comm_rel hx hnxQ (ratAdd_neg_right_rel hx hnx))
    (ratAdd_comm_rel hx heta hsx)).mpr h0sx
  obtain ⟨ap, hAbsP, hapE⟩ := ratAbs_mul_small hy hM h0M heta hetaM hyBound hp hAbsX hnxEta
  have hpQ := ratMul_value_mem hp
  obtain ⟨np, hnp, hapQ, _, _, hnpLE⟩ := hAbsP
  have hnpQ := funcFoundational_value_mem ratNegGraph_isFunc hnp
  have hnpE := ratLE_lt_trans hnpQ hapQ he hnpLE hapE
  exact ratLT_add_left_local hnpQ he hpQ hnpE (ratAdd_neg_right_rel hpQ hnp) hs

private theorem rational_product_lower {x y p eta e M sx sy s : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (heta : eta ∈ rationalsTA) (he : e ∈ rationalsTA) (h0e : RatLT ratZero e)
    (hM : M ∈ rationalsTA) (h0M : RatLT ratZero M) (hetaM : RatMul eta M e)
    (hsx : RatAdd x eta sx) (h0sx : RatLT ratZero sx)
    (hsy : RatAdd y eta sy) (h0sy : RatLT ratZero sy)
    (hxBound : ∀ r, RatAbs x r → RatLE r M) (hyBound : ∀ r, RatAbs y r → RatLE r M)
    (hp : RatMul x y p) (hs : RatAdd p e s) : RatLT ratZero s := by
  rcases ratLE_total ratZero_mem_rationalsTA hx with h0x | hx0
  · rcases ratLE_total ratZero_mem_rationalsTA hy with h0y | hy0
    · have hpQ := ratMul_value_mem hp
      have h0p := ratLE_mul_nonnegative_left_local ratZero_mem_rationalsTA hy hx h0y h0x
        (ratMul_zero_right hx) hp
      have hps := ratLT_add_left_local ratZero_mem_rationalsTA he hpQ h0e
        (ratAdd_zero_right_rel hpQ) hs
      exact ratLE_lt_trans ratZero_mem_rationalsTA hpQ
        (funcFoundational_value_mem ratAddGraph_isFunc hs) h0p hps
    · exact small_nonpositive_factor hy hx heta he hM h0M hetaM hy0 hsy h0sy hxBound
        (ratMul_comm_rel hx hy hp) hs
  · exact small_nonpositive_factor hx hy heta he hM h0M hetaM hx0 hsx h0sx hyBound hp hs

private theorem asymptoticLE_zero_mul {a b : RationalCauchySequence.{u}}
    (ha0 : AsymptoticLE (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA) a)
    (hb0 : AsymptoticLE (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA) b) :
    AsymptoticLE (RationalCauchySequence.constant ratZero ratZero_mem_rationalsTA) (a.mul b) := by
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  obtain ⟨_, Ba, hBa, h0Ba, hBaBound⟩ :=
    TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp a.property)
  obtain ⟨_, Bb, hBb, h0Bb, hBbBound⟩ :=
    TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp b.property)
  obtain ⟨S, hS, hsumS⟩ := ratAdd_exists hBa hBb
  have hSBounds := ratAdd_nonnegative_bounds hBa hBb h0Ba h0Bb hsumS
  -- B = Ba + Bb + 1 es una cota común positiva. M = B + 1 determina la tolerancia.
  obtain ⟨B, hB, hsumB⟩ := ratAdd_exists hS ratOne_mem_rationalsTA
  have hBBounds := ratAdd_nonnegative_bounds hS ratOne_mem_rationalsTA hSBounds.1
    ratZero_lt_one.1 hsumB
  have h0B := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA ratOne_mem_rationalsTA
    hB ratZero_lt_one hBBounds.2.2
  obtain ⟨M, hM, hsumM⟩ := ratAdd_exists hB ratOne_mem_rationalsTA
  have hMBounds := ratAdd_nonnegative_bounds hB ratOne_mem_rationalsTA h0B.1
    ratZero_lt_one.1 hsumM
  have hSM := ratLE_trans hS hB hM hBBounds.2.1 hMBounds.2.1
  have hBaM := ratLE_trans hBa hS hM hSBounds.2.1 hSM
  have hBbM := ratLE_trans hBb hS hM hSBounds.2.2 hSM
  have h0M := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA hB hM h0B hMBounds.2.1
  intro e he h0e
  obtain ⟨eta, heta, hdiv⟩ := ratDiv_exists he (mem_ratNonzeroTA_iff.mpr ⟨hM, Ne.symm h0M.2⟩)
  have h0eta := ratDiv_positive he hM h0e h0M hdiv
  have hetaM := ratDiv_mul_denominator he hM h0M hdiv
  obtain ⟨N, hN, haTail⟩ := ha0 eta heta h0eta
  obtain ⟨L, hL, hbTail⟩ := hb0 eta heta h0eta
  obtain ⟨K, hK, hNK, hLK⟩ := common_upper_index hN hL
  refine ⟨K, hK, ?_⟩
  intro n hn hKn z p s hz hp hs
  have ez := (constantSequence_value_iff ratZero_mem_rationalsTA hn).mp hz
  subst z
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  obtain ⟨sx, _, hsx⟩ := ratAdd_exists hxQ heta
  obtain ⟨sy, _, hsy⟩ := ratAdd_exists hyQ heta
  have h0sx := haTail n hn (tail_index_trans hNK hKn) ratZero x sx
    ((constantSequence_value_iff ratZero_mem_rationalsTA hn).mpr rfl) hx hsx
  have h0sy := hbTail n hn (tail_index_trans hLK hKn) ratZero y sy
    ((constantSequence_value_iff ratZero_mem_rationalsTA hn).mpr rfl) hy hsy
  have hprod := (seqMul_value_iff ha hb hn hx hy (sequenceValue_mem (seqMul_mem ha hb) hp)).mp hp
  exact rational_product_lower hxQ hyQ heta he h0e hM h0M hetaM hsx h0sx hsy h0sy
    (fun r hr => ratLE_trans (ratAbs_mem hr).2 hBa hM (hBaBound n hn x r hx hr) hBaM)
    (fun r hr => ratLE_trans (ratAbs_mem hr).2 hBb hM (hBbBound n hn y r hy hr) hBbM) hprod hs

namespace CauchyQuotient

/-- Trasladar ambos lados por la misma clase conserva el orden (§9.10.1). -/
theorem add_le_add_right {x y : CauchyQuotient.{u}} (hxy : x.le y)
    (z : CauchyQuotient.{u}) : (x.add z).le (y.add z) := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  obtain ⟨c, rfl⟩ := ofSequence_surjective z
  rw [add_ofSequence, add_ofSequence]
  exact ofSequence_le_iff.mpr (asymptoticLE_add_right (ofSequence_le_iff.mp hxy))

/-- El producto de clases no negativas es no negativo (§9.10.2). -/
theorem mul_nonneg {x y : CauchyQuotient.{u}} (hx : zero.le x) (hy : zero.le y) :
    zero.le (x.mul y) := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  obtain ⟨b, rfl⟩ := ofSequence_surjective y
  rw [mul_ofSequence]
  exact ofSequence_le_iff.mpr
    (asymptoticLE_zero_mul (ofSequence_le_iff.mp hx) (ofSequence_le_iff.mp hy))

/-- Cuerpo, orden total y compatibilidad con la suma y el producto (§9.10.3). -/
def OrderedFieldLaws : Prop :=
  (CommutativeRingLaws.{u} ∧ (zero : CauchyQuotient.{u}) ≠ one ∧
    ∀ x : CauchyQuotient.{u}, x ≠ zero →
      ∃ y : CauchyQuotient.{u}, y ≠ zero ∧ x.mul y = one ∧ y.mul x = one) ∧
  ((∀ x : CauchyQuotient.{u}, x.le x) ∧
    (∀ x y : CauchyQuotient.{u}, x.le y → y.le x → x = y) ∧
    (∀ x y z : CauchyQuotient.{u}, x.le y → y.le z → x.le z) ∧
    (∀ x y : CauchyQuotient.{u}, x.le y ∨ y.le x)) ∧
  (∀ x y z : CauchyQuotient.{u}, x.le y → (x.add z).le (y.add z)) ∧
  (∀ x y : CauchyQuotient.{u}, zero.le x → zero.le y → zero.le (x.mul y))

/-- El tercero excluido se hereda del paquete de cuerpo y de la totalidad del orden. -/
theorem ordered_field_package (em : ∀ p : Prop, p ∨ ¬p) : OrderedFieldLaws.{u} :=
  ⟨field_package em, total_order_package em, fun _ _ _ h => add_le_add_right h _,
    fun _ _ => mul_nonneg⟩

end CauchyQuotient

/-- La copia canónica es una incrustación de cuerpos ordenados (§9.10.4). -/
theorem rationalEmbedding_ordered_field (em : ∀ p : Prop, p ∨ ¬p) :
    CauchyQuotient.OrderedFieldLaws.{u} ∧
    IsFuncFoundational rationalsTA cauchyQuotientTA (rationalEmbeddingGraph : ZFSet.{u}) ∧
    (∀ (q : ZFSet.{u}) (hq : q ∈ rationalsTA),
      ZFSet.pair q (rationalEmbedding q hq).val ∈ rationalEmbeddingGraph) ∧
    (∀ (q r : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA),
      rationalEmbedding q hq = rationalEmbedding r hr → q = r) ∧
    rationalEmbedding (ratZero : ZFSet.{u}) ratZero_mem_rationalsTA = CauchyQuotient.zero ∧
    rationalEmbedding (ratOne : ZFSet.{u}) ratOne_mem_rationalsTA = CauchyQuotient.one ∧
    (∀ (q r s : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA),
      RatAdd q r s → (rationalEmbedding q hq).add (rationalEmbedding r hr) = rationalEmbedding s hs) ∧
    (∀ (q r s : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA) (hs : s ∈ rationalsTA),
      RatMul q r s → (rationalEmbedding q hq).mul (rationalEmbedding r hr) = rationalEmbedding s hs) ∧
    (∀ (q r : ZFSet.{u}) (hq : q ∈ rationalsTA) (hr : r ∈ rationalsTA),
      RatLE q r ↔ (rationalEmbedding q hq).le (rationalEmbedding r hr)) :=
  ⟨CauchyQuotient.ordered_field_package em, rationalEmbeddingGraph_isFunc,
    rationalEmbeddingGraph_value, fun _ _ hq hr => (rationalEmbedding_eq_iff hq hr).mp,
    rationalEmbedding_zero, rationalEmbedding_one, fun _ _ _ => rationalEmbedding_add,
    fun _ _ _ => rationalEmbedding_mul, rationalEmbedding_le_iff⟩

end TratadoAnalisis.Cauchy
