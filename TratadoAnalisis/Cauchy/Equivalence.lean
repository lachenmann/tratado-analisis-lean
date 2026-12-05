import TratadoAnalisis.Cauchy.CauchySequences
import TratadoAnalisis.Cauchy.BoundedSequences

/-! Equivalencia de sucesiones racionales de Cauchy por diferencia de límite cero. -/

namespace TratadoAnalisis.Cauchy

universe u

open Naturals.Foundational Naturals.ArithmeticBridge
open Integers.Order
open Rationals.Construction Rationals.Additive Rationals.Algebra
open Rationals.TotalOrder Rationals.Signs Rationals.AbsoluteValue
open RationalSequences SequenceOperations RationalDistance RationalConvergence CauchySequences

/-- Elementos del conjunto conjuntista de sucesiones racionales de Cauchy. -/
abbrev RationalCauchySequence := {q : ZFSet.{u} // q ∈ cauchySequences}

/-- La sucesión constante de valor racional, como elemento de `cauchySequences`. -/
def RationalCauchySequence.constant (c : ZFSet.{u}) (hc : c ∈ rationalsTA) :
    RationalCauchySequence.{u} :=
  ⟨constantSequence c, TA_PRO_00114_constant_mem_cauchySequences hc⟩

/-- La diferencia puntual converge al cero racional del tratado. -/
def CauchyEquivalent (a b : RationalCauchySequence.{u}) : Prop :=
  RationalConverges (seqSub a.val b.val) ratZero

private theorem withinDistance_sub_zero_iff {x y t e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (ht : RatSub x y t) :
    WithinDistance t ratZero e ↔ WithinDistance x y e := by
  have htQ := ratSub_value_mem ht
  have hzero : RatSub t ratZero t :=
    (ratSub_iff_add htQ ratZero_mem_rationalsTA htQ).mpr (ratAdd_zero_right_rel htQ)
  constructor
  · rintro ⟨r, ⟨s, hs, habs⟩, hre⟩
    have eq := RatSub_unique htQ ratZero_mem_rationalsTA hs hzero
    subst s
    exact ⟨r, ⟨t, ht, habs⟩, hre⟩
  · rintro ⟨r, ⟨s, hs, habs⟩, hre⟩
    have eq := RatSub_unique hx hy hs ht
    subst s
    exact ⟨r, ⟨t, hzero, habs⟩, hre⟩

/-- Los valores de las dos sucesiones se acercan en un mismo índice. -/
def CloseAtSameIndex (a b : ZFSet.{u}) : Prop :=
  ∀ e : ZFSet.{u}, e ∈ rationalsTA → RatLT ratZero e →
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
      ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
        ∀ x y : ZFSet.{u}, SequenceValue a n x → SequenceValue b n y → WithinDistance x y e

/-- La diferencia converge a cero si y solo si los valores se acercan en el mismo índice. -/
theorem cauchyEquivalent_iff_close (a b : RationalCauchySequence.{u}) :
    CauchyEquivalent a b ↔ CloseAtSameIndex a.val b.val := by
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have hsub := seqSub_mem ha hb
  constructor
  · intro h e he hepos
    obtain ⟨N, hN, htail⟩ := h.2.2 e he hepos
    refine ⟨N, hN, ?_⟩
    intro n hn hNn x y hx hy
    have hxQ := sequenceValue_mem ha hx
    have hyQ := sequenceValue_mem hb hy
    obtain ⟨t, htQ, ht⟩ := ratSub_exists hxQ hyQ
    have hv := (seqSub_value_iff ha hb hn hx hy htQ).mpr ht
    exact (withinDistance_sub_zero_iff hxQ hyQ ht).mp (htail n hn hNn t hv)
  · intro h
    refine ⟨hsub, ratZero_mem_rationalsTA, ?_⟩
    intro e he hepos
    obtain ⟨N, hN, htail⟩ := h e he hepos
    refine ⟨N, hN, ?_⟩
    intro n hn hNn t hv
    obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
    obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
    have ht := (seqSub_value_iff ha hb hn hx hy (sequenceValue_mem hsub hv)).mp hv
    exact (withinDistance_sub_zero_iff hxQ hyQ ht).mpr (htail n hn hNn x y hx hy)

theorem cauchyEquivalent_refl (a : RationalCauchySequence.{u}) : CauchyEquivalent a a := by
  apply (cauchyEquivalent_iff_close a a).mpr
  intro e _ hepos
  refine ⟨∅, omegaTA_isInductive.1, ?_⟩
  intro n hn _ x y hx hy
  have ha := cauchySequences_subset a.property
  have eq := sequenceValue_unique ha hn hx hy
  subst y
  exact withinDistance_self (sequenceValue_mem ha hx) hepos

theorem cauchyEquivalent_symm {a b : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) : CauchyEquivalent b a := by
  apply (cauchyEquivalent_iff_close b a).mpr
  intro e he hepos
  obtain ⟨N, hN, htail⟩ := (cauchyEquivalent_iff_close a b).mp hab e he hepos
  refine ⟨N, hN, ?_⟩
  intro n hn hNn y x hy hx
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hyQ := sequenceValue_mem (cauchySequences_subset b.property) hy
  exact withinDistance_symm hxQ hyQ (htail n hn hNn x y hx hy)

/-- Transitividad del orden de los índices, para pasar a una cola común. -/
theorem tail_index_trans {a b c : ZFSet.{u}}
    (hab : NatLETA a b) (hbc : NatLETA b c) : NatLETA a c := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hbc.2.1
  exact (NatLETA_natEncode_iff A C).mpr
    (Nat.le_trans ((NatLETA_natEncode_iff A B).mp hab) ((NatLETA_natEncode_iff B C).mp hbc))

theorem cauchyEquivalent_trans {a b c : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) (hbc : CauchyEquivalent b c) : CauchyEquivalent a c := by
  apply (cauchyEquivalent_iff_close a c).mpr
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨N, hN, habTail⟩ := (cauchyEquivalent_iff_close a b).mp hab d hd hdpos
  obtain ⟨M, hM, hbcTail⟩ := (cauchyEquivalent_iff_close b c).mp hbc d hd hdpos
  obtain ⟨K, hK, hNK, hMK⟩ := common_upper_index hN hM
  refine ⟨K, hK, ?_⟩
  intro n hn hKn x z hx hz
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ :=
    sequenceValue_exists_unique (cauchySequences_subset b.property) hn
  have hxQ := sequenceValue_mem (cauchySequences_subset a.property) hx
  have hzQ := sequenceValue_mem (cauchySequences_subset c.property) hz
  -- La triangular aplica la identidad (x - y) + (y - z) = x - z.
  exact withinDistance_triangle hxQ hyQ hzQ hd hdouble
    (habTail n hn (tail_index_trans hNK hKn) x y hx hy)
    (hbcTail n hn (tail_index_trans hMK hKn) y z hy hz)

theorem cauchyEquivalent_equivalence : Equivalence CauchyEquivalent.{u} where
  refl := cauchyEquivalent_refl
  symm := cauchyEquivalent_symm
  trans := cauchyEquivalent_trans

/-! ## Suma puntual y compatibilidad con la equivalencia -/

open Naturals.Recursion

private theorem withinDistance_translate_rel {x y z xz yz e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA) (hz : z ∈ rationalsTA)
    (hxz : RatAdd x z xz) (hyz : RatAdd y z yz)
    (h : WithinDistance x y e) : WithinDistance xz yz e := by
  obtain ⟨r, hr, hre⟩ := h
  obtain ⟨s, hs, _⟩ := distance_exists_unique
    (funcFoundational_value_mem ratAddGraph_isFunc hxz)
    (funcFoundational_value_mem ratAddGraph_isFunc hyz)
  have eq := distance_translate hx hy hz hxz hyz hr hs
  exact ⟨s, hs, eq.symm ▸ hre⟩

private theorem withinDistance_add_pair {x y x' y' s t d e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hx' : x' ∈ rationalsTA) (hy' : y' ∈ rationalsTA)
    (hs : RatAdd x y s) (ht : RatAdd x' y' t)
    (hd : d ∈ rationalsTA) (hdouble : RatAdd d d e)
    (hxx' : WithinDistance x x' d) (hyy' : WithinDistance y y' d) :
    WithinDistance s t e := by
  obtain ⟨m, hm, hmid⟩ := ratAdd_exists hx' hy
  have hsm := withinDistance_translate_rel hx hx' hy hs hmid hxx'
  have hmt := withinDistance_translate_rel hy hy' hx'
    (ratAdd_comm_rel hx' hy hmid) (ratAdd_comm_rel hx' hy' ht) hyy'
  exact withinDistance_triangle
    (funcFoundational_value_mem ratAddGraph_isFunc hs) hm
    (funcFoundational_value_mem ratAddGraph_isFunc ht) hd hdouble hsm hmt

private theorem seqAdd_value_parts {a b n s : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hn : n ∈ omegaTA)
    (hs : SequenceValue (seqAdd a b) n s) :
    ∃ x y : ZFSet.{u}, (x ∈ rationalsTA ∧ SequenceValue a n x) ∧
      (y ∈ rationalsTA ∧ SequenceValue b n y) ∧ RatAdd x y s := by
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  have hsQ := sequenceValue_mem (seqAdd_mem ha hb) hs
  exact ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, (seqAdd_value_iff ha hb hn hx hy hsQ).mp hs⟩

/-- La suma puntual de dos sucesiones racionales de Cauchy es de Cauchy. -/
theorem seqAdd_mem_cauchySequences {a b : ZFSet.{u}}
    (ha : a ∈ cauchySequences) (hb : b ∈ cauchySequences) :
    seqAdd a b ∈ cauchySequences := by
  have hca := TA_DEF_00111_mem_cauchySequences_iff.mp ha
  have hcb := TA_DEF_00111_mem_cauchySequences_iff.mp hb
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨seqAdd_mem hca.1 hcb.1, ?_⟩
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨M, hM, haTail⟩ := hca.2 d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := hcb.2 d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro m n hm hn hKm hKn s t hs ht
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hsumS⟩ := seqAdd_value_parts hca.1 hcb.1 hm hs
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hsumT⟩ := seqAdd_value_parts hca.1 hcb.1 hn ht
  have hxx' := haTail m n hm hn
    (tail_index_trans hMK hKm) (tail_index_trans hMK hKn) x x' hx hx'
  have hyy' := hbTail m n hm hn
    (tail_index_trans hNK hKm) (tail_index_trans hNK hKn) y y' hy hy'
  exact withinDistance_add_pair hxQ hyQ hx'Q hy'Q hsumS hsumT hd hdouble hxx' hyy'

/-- Suma puntual en el subtipo de sucesiones de Cauchy. -/
def RationalCauchySequence.add (a b : RationalCauchySequence.{u}) :
    RationalCauchySequence.{u} :=
  ⟨seqAdd a.val b.val, seqAdd_mem_cauchySequences a.property b.property⟩

/-- La suma puntual respeta la equivalencia simultáneamente en ambos sumandos. -/
theorem cauchyEquivalent_add_congr {a a' b b' : RationalCauchySequence.{u}}
    (haa' : CauchyEquivalent a a') (hbb' : CauchyEquivalent b b') :
    CauchyEquivalent (a.add b) (a'.add b') := by
  apply (cauchyEquivalent_iff_close (a.add b) (a'.add b')).mpr
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have ha' := cauchySequences_subset a'.property
  have hb' := cauchySequences_subset b'.property
  intro e he hepos
  obtain ⟨d, hd, hdpos, hdouble⟩ := positive_half he hepos
  obtain ⟨M, hM, haTail⟩ := (cauchyEquivalent_iff_close a a').mp haa' d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := (cauchyEquivalent_iff_close b b').mp hbb' d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro n hn hKn s t hs ht
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hsumS⟩ := seqAdd_value_parts ha hb hn hs
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hsumT⟩ := seqAdd_value_parts ha' hb' hn ht
  exact withinDistance_add_pair hxQ hyQ hx'Q hy'Q hsumS hsumT hd hdouble
    (haTail n hn (tail_index_trans hMK hKn) x x' hx hx')
    (hbTail n hn (tail_index_trans hNK hKn) y y' hy hy')

/-! ## Producto puntual y compatibilidad con la equivalencia -/

open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.OrderDefinition Rationals.TotalOrder Rationals.Signs Rationals.AbsoluteValue Rationals.Field
open Rationals.StrictOrder Rationals.OrderedFieldCompatibility Rationals.NoSupremumSqrtTwo
open Rationals.Division Rationals.PositiveProducts
open BoundedSequences

/-- Multiplicatividad del valor absoluto de los racionales del tratado. -/
theorem ratAbs_mul_rel {x y p ax ay s : ZFSet.{u}}
    (hp : RatMul x y p) (hx : RatAbs x ax) (hy : RatAbs y ay)
    (hs : RatMul ax ay s) : RatAbs p s := by
  obtain ⟨r, hr, _⟩ := ratAbs_exists_unique (ratMul_value_mem hp)
  obtain ⟨t, ht, _⟩ := ratAbs_exists_unique (ratMul_value_mem hs)
  have hxQ := (ratAbs_mem hx).1
  have hyQ := (ratAbs_mem hy).1
  have haxQ := (ratAbs_mem hx).2
  have hayQ := (ratAbs_mem hy).2
  have h0s : RatLE ratZero s :=
    ratLE_mul_nonnegative_compat ratZero_mem_rationalsTA haxQ hayQ
      (ratAbs_nonnegative hx) (ratAbs_nonnegative hy) (ratMul_zero_left hayQ) hs
  have htSelf : RatAbs s s := (ratAbs_of_nonnegative ht h0s) ▸ ht
  obtain ⟨rx, hrx, _, hax, _, _⟩ := hx
  obtain ⟨ry, hry, _, hay, _, _⟩ := hy
  have hrs : r = s := by
    rcases hax with rfl | rfl <;> rcases hay with rfl | rfl
    · have he := RatMul_unique hxQ hyQ hp hs
      exact (ratAbs_of_nonnegative hr (he.symm ▸ h0s)).trans he
    · exact (ratAbs_neg (ratMul_neg_right_rel hxQ hyQ hry hp hs) hr htSelf).symm
    · exact (ratAbs_neg (ratMul_neg_left_rel hxQ hyQ hrx hp hs) hr htSelf).symm
    · have he := ratMul_neg_neg_general hxQ hyQ hrx hry hp hs
      exact (ratAbs_of_nonnegative hr (he ▸ h0s)).trans he.symm
  rwa [hrs] at hr


private theorem product_difference_identity {x y x' y' p p' dx dy u v w : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hx' : x' ∈ rationalsTA) (hy' : y' ∈ rationalsTA)
    (hp : RatMul x y p) (hp' : RatMul x' y' p')
    (hdx : RatSub x x' dx) (hdy : RatSub y y' dy)
    (hu : RatMul dx y u) (hv : RatMul x' dy v) (hw : RatAdd u v w) : RatSub p p' w := by
  have hdxQ := ratSub_value_mem hdx
  have hdyQ := ratSub_value_mem hdy
  have huQ := ratMul_value_mem hu
  have hvQ := ratMul_value_mem hv
  have hpQ := ratMul_value_mem hp
  have hp'Q := ratMul_value_mem hp'
  have hwQ := funcFoundational_value_mem ratAddGraph_isFunc hw
  obtain ⟨m, hmQ, hm⟩ := ratMul_exists hx' hy
  obtain ⟨s, _, hs⟩ := ratAdd_exists huQ hmQ
  have ep := ratAdd_mul_right hdxQ hx' hy (ratSub_add_cancel hx hx' hdx) hp hu hm hs
  have hus : RatAdd u m p := ep ▸ hs
  obtain ⟨t, _, ht⟩ := ratAdd_exists hvQ hp'Q
  have em := ratMul_add_left hx' hdyQ hy' (ratSub_add_cancel hy hy' hdy) hm hv hp' ht
  have hvt : RatAdd v p' m := em ▸ ht
  obtain ⟨r, _, hr⟩ := ratAdd_exists hwQ hp'Q
  have er := ratAdd_assoc huQ hvQ hp'Q hw hr hvt hus
  have hwp : RatAdd w p' p := er ▸ hr
  exact (ratSub_iff_add hpQ hp'Q hwQ).mpr hwp


/-- Un factor acotado por M multiplica un error menor que d en uno menor que d·M. -/
theorem ratAbs_mul_small {x y p r M d e : ZFSet.{u}}
    (hy : y ∈ rationalsTA) (hM : M ∈ rationalsTA) (hMpos : RatLT ratZero M)
    (hd : d ∈ rationalsTA) (hde : RatMul d M e)
    (hyBound : ∀ a, RatAbs y a → RatLE a M)
    (hp : RatMul x y p) (hr : RatAbs x r) (hrd : RatLT r d) :
    ∃ s : ZFSet.{u}, RatAbs p s ∧ RatLT s e := by
  obtain ⟨ay, hay, _⟩ := ratAbs_exists_unique hy
  have hrQ := (ratAbs_mem hr).2
  have hayQ := (ratAbs_mem hay).2
  obtain ⟨s, hsQ, hs⟩ := ratMul_exists hrQ hayQ
  obtain ⟨rM, hrMQ, hrM⟩ := ratMul_exists hrQ hM
  have hle := ratLE_mul_nonnegative_left_local hayQ hM hrQ
    (hyBound ay hay) (ratAbs_nonnegative hr) hs hrM
  have hlt := ratLT_mul_positive_right hrQ hd hM hrd hMpos hrM hde
  exact ⟨s, ratAbs_mul_rel hp hr hay hs,
    ratLE_lt_trans hsQ hrMQ (ratMul_value_mem hde) hle hlt⟩

private theorem exists_mul_tolerance {B C e : ZFSet.{u}}
    (hB : B ∈ rationalsTA) (hC : C ∈ rationalsTA)
    (h0B : RatLE ratZero B) (h0C : RatLE ratZero C)
    (he : e ∈ rationalsTA) (hepos : RatLT ratZero e) :
    ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧
      ∀ {x y x' y' p p' : ZFSet.{u}},
        x ∈ rationalsTA → y ∈ rationalsTA → x' ∈ rationalsTA → y' ∈ rationalsTA →
        (∀ r, RatAbs y r → RatLE r B) → (∀ r, RatAbs x' r → RatLE r C) →
        RatMul x y p → RatMul x' y' p' →
        WithinDistance x x' d → WithinDistance y y' d → WithinDistance p p' e := by
  obtain ⟨half, hhalf, hhalfPos, hdouble⟩ := positive_half he hepos
  obtain ⟨BC, hBC, hsum⟩ := ratAdd_exists hB hC
  have hBCBounds := ratAdd_nonnegative_bounds hB hC h0B h0C hsum
  obtain ⟨M, hM, hsumOne⟩ := ratAdd_exists hBC ratOne_mem_rationalsTA
  have hMBounds := ratAdd_nonnegative_bounds hBC ratOne_mem_rationalsTA
    hBCBounds.1 ratZero_lt_one.1 hsumOne
  have hBM := ratLE_trans hB hBC hM hBCBounds.2.1 hMBounds.2.1
  have hCM := ratLE_trans hC hBC hM hBCBounds.2.2 hMBounds.2.1
  have hMpos := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA ratOne_mem_rationalsTA
    hM ratZero_lt_one hMBounds.2.2
  have hMne := mem_ratNonzeroTA_iff.mpr ⟨hM, Ne.symm hMpos.2⟩
  obtain ⟨d, hd, hdiv⟩ := ratDiv_exists hhalf hMne
  have hdpos := ratDiv_positive hhalf hM hhalfPos hMpos hdiv
  have hmul := ratDiv_mul_denominator hhalf hM hMpos hdiv
  refine ⟨d, hd, hdpos, ?_⟩
  intro x y x' y' p p' hx hy hx' hy' hyBound hx'Bound hp hp' hxx' hyy'
  obtain ⟨rx, ⟨dx, hdx, hAbsDx⟩, hsmallDx⟩ := hxx'
  obtain ⟨ry, ⟨dy, hdy, hAbsDy⟩, hsmallDy⟩ := hyy'
  have hdyQ := ratSub_value_mem hdy
  obtain ⟨u, huQ, hu⟩ := ratMul_exists (ratSub_value_mem hdx) hy
  obtain ⟨v, hvQ, hv⟩ := ratMul_exists hx' hdyQ
  obtain ⟨w, hwQ, hw⟩ := ratAdd_exists huQ hvQ
  have hdiff := product_difference_identity hx hy hx' hy' hp hp' hdx hdy hu hv hw
  obtain ⟨au, hAbsU, huSmall⟩ := ratAbs_mul_small hy hM hMpos hd hmul
    (fun r hr => ratLE_trans (ratAbs_mem hr).2 hB hM (hyBound r hr) hBM)
    hu hAbsDx hsmallDx
  obtain ⟨av, hAbsV, hvSmall⟩ := ratAbs_mul_small hx' hM hMpos hd hmul
    (fun r hr => ratLE_trans (ratAbs_mem hr).2 hC hM (hx'Bound r hr) hCM)
    (ratMul_comm_rel hx' hdyQ hv) hAbsDy hsmallDy
  obtain ⟨aw, hAbsW, _⟩ := ratAbs_exists_unique hwQ
  have hauQ := (ratAbs_mem hAbsU).2
  have havQ := (ratAbs_mem hAbsV).2
  obtain ⟨s, hsQ, hs⟩ := ratAdd_exists hauQ havQ
  have hle := ratAbs_triangle hAbsU hAbsV hAbsW hw hs
  have hlt := ratAdd_pair_lt hauQ havQ hhalf hhalf huSmall hvSmall hs hdouble
  exact ⟨aw, ⟨w, hdiff, hAbsW⟩, ratLE_lt_trans (ratAbs_mem hAbsW).2 hsQ he hle hlt⟩

private theorem seqMul_value_parts {a b n p : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hb : b ∈ rationalSequences) (hn : n ∈ omegaTA)
    (hp : SequenceValue (seqMul a b) n p) :
    ∃ x y : ZFSet.{u}, (x ∈ rationalsTA ∧ SequenceValue a n x) ∧
      (y ∈ rationalsTA ∧ SequenceValue b n y) ∧ RatMul x y p := by
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hb hn
  have hpQ := sequenceValue_mem (seqMul_mem ha hb) hp
  exact ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, (seqMul_value_iff ha hb hn hx hy hpQ).mp hp⟩

/-- El producto puntual de dos sucesiones racionales de Cauchy es de Cauchy (§9.5.1). -/
theorem seqMul_mem_cauchySequences {a b : ZFSet.{u}}
    (ha : a ∈ cauchySequences) (hb : b ∈ cauchySequences) :
    seqMul a b ∈ cauchySequences := by
  have hca := TA_DEF_00111_mem_cauchySequences_iff.mp ha
  have hcb := TA_DEF_00111_mem_cauchySequences_iff.mp hb
  obtain ⟨_, C, hC, h0C, haBound⟩ := TA_THM_00060_cauchy_bounded hca
  obtain ⟨_, B, hB, h0B, hbBound⟩ := TA_THM_00060_cauchy_bounded hcb
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨seqMul_mem hca.1 hcb.1, ?_⟩
  intro e he hepos
  obtain ⟨d, hd, hdpos, hmul⟩ := exists_mul_tolerance hB hC h0B h0C he hepos
  obtain ⟨M, hM, haTail⟩ := hca.2 d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := hcb.2 d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro m n hm hn hKm hKn p p' hp hp'
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hprod⟩ := seqMul_value_parts hca.1 hcb.1 hm hp
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hprod'⟩ := seqMul_value_parts hca.1 hcb.1 hn hp'
  exact hmul hxQ hyQ hx'Q hy'Q
    (fun r hr => hbBound m hm y r hy hr) (fun r hr => haBound n hn x' r hx' hr)
    hprod hprod'
    (haTail m n hm hn (tail_index_trans hMK hKm) (tail_index_trans hMK hKn) x x' hx hx')
    (hbTail m n hm hn (tail_index_trans hNK hKm) (tail_index_trans hNK hKn) y y' hy hy')

/-- Producto puntual en el subtipo de sucesiones de Cauchy. -/
def RationalCauchySequence.mul (a b : RationalCauchySequence.{u}) :
    RationalCauchySequence.{u} :=
  ⟨seqMul a.val b.val, seqMul_mem_cauchySequences a.property b.property⟩

/-- El producto puntual respeta la equivalencia en ambos factores (§9.5.2). -/
theorem cauchyEquivalent_mul_congr {a a' b b' : RationalCauchySequence.{u}}
    (haa' : CauchyEquivalent a a') (hbb' : CauchyEquivalent b b') :
    CauchyEquivalent (a.mul b) (a'.mul b') := by
  apply (cauchyEquivalent_iff_close (a.mul b) (a'.mul b')).mpr
  have ha := cauchySequences_subset a.property
  have hb := cauchySequences_subset b.property
  have ha' := cauchySequences_subset a'.property
  have hb' := cauchySequences_subset b'.property
  obtain ⟨_, B, hB, h0B, hbBound⟩ :=
    TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp b.property)
  obtain ⟨_, C, hC, h0C, ha'Bound⟩ :=
    TA_THM_00060_cauchy_bounded (TA_DEF_00111_mem_cauchySequences_iff.mp a'.property)
  intro e he hepos
  obtain ⟨d, hd, hdpos, hmul⟩ := exists_mul_tolerance hB hC h0B h0C he hepos
  obtain ⟨M, hM, haTail⟩ := (cauchyEquivalent_iff_close a a').mp haa' d hd hdpos
  obtain ⟨N, hN, hbTail⟩ := (cauchyEquivalent_iff_close b b').mp hbb' d hd hdpos
  obtain ⟨K, hK, hMK, hNK⟩ := common_upper_index hM hN
  refine ⟨K, hK, ?_⟩
  intro n hn hKn p p' hp hp'
  obtain ⟨x, y, ⟨hxQ, hx⟩, ⟨hyQ, hy⟩, hprod⟩ := seqMul_value_parts ha hb hn hp
  obtain ⟨x', y', ⟨hx'Q, hx'⟩, ⟨hy'Q, hy'⟩, hprod'⟩ := seqMul_value_parts ha' hb' hn hp'
  exact hmul hxQ hyQ hx'Q hy'Q
    (fun r hr => hbBound n hn y r hy hr) (fun r hr => ha'Bound n hn x' r hx' hr)
    hprod hprod'
    (haTail n hn (tail_index_trans hMK hKn) x x' hx hx')
    (hbTail n hn (tail_index_trans hNK hKn) y y' hy hy')

/-! ## Opuesto puntual y compatibilidad con la equivalencia -/

/-- Tomar ambos opuestos conserva la cota de distancia. -/
theorem withinDistance_neg_pair {x y nx ny e : ZFSet.{u}}
    (hnx : RatNeg x nx) (hny : RatNeg y ny)
    (hclose : WithinDistance x y e) : WithinDistance nx ny e := by
  obtain ⟨r, ⟨d, hd, habs⟩, hre⟩ := hclose
  have hx := (mem_ratNegGraph.mp hnx).1
  have hy := (mem_ratNegGraph.mp hny).1
  have hnxQ := funcFoundational_value_mem ratNegGraph_isFunc hnx
  have hnyQ := funcFoundational_value_mem ratNegGraph_isFunc hny
  obtain ⟨nd, hndQ, hnd⟩ := ratNeg_exists (ratSub_value_mem hd)
  obtain ⟨s, _, hs⟩ := ratAdd_exists hndQ hnyQ
  have eq := RatNeg_unique hx (ratNeg_add hnd hny (ratSub_add_cancel hx hy hd) hs) hnx
  have hsub : RatSub nx ny nd := (ratSub_iff_add hnxQ hnyQ hndQ).mpr (eq ▸ hs)
  obtain ⟨t, ht, _⟩ := ratAbs_exists_unique hndQ
  exact ⟨t, ⟨nd, hsub, ht⟩, (ratAbs_neg hnd habs ht).symm ▸ hre⟩

private theorem seqNeg_value_part {a n nx : ZFSet.{u}}
    (ha : a ∈ rationalSequences) (hn : n ∈ omegaTA)
    (hnx : SequenceValue (seqNeg a) n nx) :
    ∃ x : ZFSet.{u}, SequenceValue a n x ∧ RatNeg x nx := by
  obtain ⟨x, ⟨_, hx⟩, _⟩ := sequenceValue_exists_unique ha hn
  exact ⟨x, hx, (seqNeg_value_iff ha hn hx (sequenceValue_mem (seqNeg_mem ha) hnx)).mp hnx⟩

/-- El opuesto puntual de una sucesión racional de Cauchy es de Cauchy (§9.6.3). -/
theorem seqNeg_mem_cauchySequences {a : ZFSet.{u}} (ha : a ∈ cauchySequences) :
    seqNeg a ∈ cauchySequences := by
  have hca := TA_DEF_00111_mem_cauchySequences_iff.mp ha
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨seqNeg_mem hca.1, ?_⟩
  intro e he hepos
  obtain ⟨N, hN, htail⟩ := hca.2 e he hepos
  refine ⟨N, hN, ?_⟩
  intro m n hm hn hNm hNn nx ny hnx hny
  obtain ⟨x, hx, hnegX⟩ := seqNeg_value_part hca.1 hm hnx
  obtain ⟨y, hy, hnegY⟩ := seqNeg_value_part hca.1 hn hny
  exact withinDistance_neg_pair hnegX hnegY (htail m n hm hn hNm hNn x y hx hy)

/-- Opuesto puntual en el subtipo de sucesiones de Cauchy. -/
def RationalCauchySequence.neg (a : RationalCauchySequence.{u}) : RationalCauchySequence.{u} :=
  ⟨seqNeg a.val, seqNeg_mem_cauchySequences a.property⟩

/-- El opuesto puntual respeta la equivalencia de Cauchy (§9.6.3). -/
theorem cauchyEquivalent_neg_congr {a b : RationalCauchySequence.{u}}
    (hab : CauchyEquivalent a b) : CauchyEquivalent a.neg b.neg := by
  apply (cauchyEquivalent_iff_close a.neg b.neg).mpr
  intro e he hepos
  obtain ⟨N, hN, htail⟩ := (cauchyEquivalent_iff_close a b).mp hab e he hepos
  refine ⟨N, hN, ?_⟩
  intro n hn hNn nx ny hnx hny
  obtain ⟨x, hx, hnegX⟩ := seqNeg_value_part (cauchySequences_subset a.property) hn hnx
  obtain ⟨y, hy, hnegY⟩ := seqNeg_value_part (cauchySequences_subset b.property) hn hny
  exact withinDistance_neg_pair hnegX hnegY (htail n hn hNn x y hx hy)

/-- Diferencia puntual en el subtipo de sucesiones de Cauchy. -/
def RationalCauchySequence.sub (a b : RationalCauchySequence.{u}) :
    RationalCauchySequence.{u} :=
  a.add b.neg

end TratadoAnalisis.Cauchy
