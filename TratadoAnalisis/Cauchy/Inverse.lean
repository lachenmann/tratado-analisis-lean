import TratadoAnalisis.Cauchy.Ring
import TratadoAnalisis.Rationals.InverseOrder

/-!
# Inversos en el cuerpo de Cauchy (§9.7)

La separación eventual explicita el tercero excluido. El recíproco seguro
es una sucesión conjuntista y el inverso de clases se determina por la
ecuación del producto, con existencia y unicidad.
-/

namespace TratadoAnalisis.Cauchy

universe u
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Integers.Order
open RationalSequences SequenceOperations CauchySequences RationalConvergence RationalDistance
open Rationals.Construction Rationals.Additive Rationals.Multiplicative Rationals.Algebra
open Rationals.Field Rationals.OrderDefinition Rationals.TotalOrder Rationals.Trichotomy
open Rationals.Signs Rationals.AbsoluteValue
open BoundedSequences
open Rationals.StrictOrder Rationals.NoSupremumSqrtTwo Rationals.OrderedFieldCompatibility
open Rationals.Division Rationals.PositiveProducts Rationals.InverseOrder

private theorem seqSub_constant_zero {q : ZFSet.{u}} (hq : q ∈ rationalSequences) :
    seqSub q (constantSequence ratZero) = q := by
  have h0 := constantSequence_mem (ratZero_mem_rationalsTA : (ratZero : ZFSet.{u}) ∈ rationalsTA)
  apply (TA_PRO_00107_sequence_eq_iff_values (seqSub_mem hq h0) hq).mpr
  intro n hn s x hs hx
  have hxQ := sequenceValue_mem hq hx
  have hz := (constantSequence_value_iff ratZero_mem_rationalsTA hn).mpr rfl
  have hsub := (seqSub_value_iff hq h0 hn hx hz (sequenceValue_mem (seqSub_mem hq h0) hs)).mp hs
  exact RatSub_unique hxQ ratZero_mem_rationalsTA hsub (ratSub_zero_right_rel hxQ)

/-- Criterio de nulidad de una clase de Cauchy (§9.7.1). -/
theorem CauchyQuotient.ofSequence_eq_zero_iff (a : RationalCauchySequence.{u}) :
    CauchyQuotient.ofSequence a = CauchyQuotient.zero ↔ RationalConverges a.val ratZero := by
  rw [CauchyQuotient.zero, CauchyQuotient.ofSequence_eq_iff]
  change RationalConverges (seqSub a.val (constantSequence ratZero)) ratZero ↔
    RationalConverges a.val ratZero
  rw [seqSub_constant_zero (cauchySequences_subset a.property)]

/-- Una cola separada de cero por una tolerancia racional estrictamente positiva. -/
def EventuallySeparatedFromZero (q : ZFSet.{u}) : Prop :=
  ∃ d : ZFSet.{u}, d ∈ rationalsTA ∧ RatLT ratZero d ∧
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧
      ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
        ∀ x r : ZFSet.{u}, SequenceValue q n x → RatAbs x r → RatLT d r

private theorem large_norm_of_close_to_large {x y r d e : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hd : d ∈ rationalsTA) (he : e ∈ rationalsTA) (hdouble : RatAdd d d e)
    (hr : RatAbs x r) (hfar : ¬ WithinDistance y ratZero e)
    (hclose : WithinDistance x y d) : RatLT d r := by
  have hrQ := (ratAbs_mem hr).2
  have hcontr : RatLE r d → False := by
    intro hrd
    obtain ⟨s, hs, hsd⟩ := withinDistance_symm hx hy hclose
    obtain ⟨t, ht, _⟩ := distance_exists_unique hy ratZero_mem_rationalsTA
    obtain ⟨sum, hsumQ, hsum⟩ := ratAdd_exists (distance_mem hs) hrQ
    have htri := distance_triangle hy hx ratZero_mem_rationalsTA hs
      ((distance_zero_right_iff_abs hx).mpr hr) ht hsum
    obtain ⟨u, huQ, hu⟩ := ratAdd_exists hd hrQ
    have hsu := ratLT_add_right_local (distance_mem hs) hd hrQ hsd hsum hu
    have hue := ratAdd_pair_le hd hrQ hd hd (ratLE_refl hd) hrd hu hdouble
    have hse := ratLT_of_lt_of_le_local hsumQ huQ he hsu hue
    exact hfar ⟨t, ht, ratLE_lt_trans (distance_mem ht) hsumQ he htri hse⟩
  rcases TratadoAnalisis.Rationals.Trichotomy.TA_PRO_00172_rational_trichotomy hd hrQ with
    hlt | heq | hgt
  · exact hlt
  · exact (hcontr (heq ▸ ratLE_refl hd)).elim
  · exact (hcontr hgt.1).elim

/-- La separación eventual se obtiene por tercero excluido (§9.7.2). -/
theorem eventuallySeparatedFromZero_of_not_converges
    (em : ∀ p : Prop, p ∨ ¬ p)
    {q : ZFSet.{u}} (hq : RationalCauchy q)
    (hnot : ¬ RationalConverges q ratZero) : EventuallySeparatedFromZero q := by
  have hbad : ∃ e : ZFSet.{u}, e ∈ rationalsTA ∧ RatLT ratZero e ∧
      ¬ ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ TailProperty q N (fun x => WithinDistance x ratZero e) := by
    rcases em (∃ e : ZFSet.{u}, e ∈ rationalsTA ∧ RatLT ratZero e ∧
      ¬ ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ TailProperty q N (fun x => WithinDistance x ratZero e)) with h | h
    · exact h
    · exfalso
      apply hnot
      refine ⟨hq.1, ratZero_mem_rationalsTA, ?_⟩
      intro e he hep
      rcases em (∃ N : ZFSet.{u}, N ∈ omegaTA ∧ TailProperty q N (fun x => WithinDistance x ratZero e)) with ht | ht
      · exact ht
      · exact (h ⟨e, he, hep, ht⟩).elim
  obtain ⟨e, he, hep, hbad⟩ := hbad
  obtain ⟨d, hd, hdp, hdouble⟩ := positive_half he hep
  obtain ⟨N, hN, htail⟩ := hq.2 d hd hdp
  have hfar : ∃ m : ZFSet.{u}, m ∈ omegaTA ∧ NatLETA N m ∧
      ∃ y : ZFSet.{u}, SequenceValue q m y ∧ ¬ WithinDistance y ratZero e := by
    rcases em (∃ m : ZFSet.{u}, m ∈ omegaTA ∧ NatLETA N m ∧
      ∃ y : ZFSet.{u}, SequenceValue q m y ∧ ¬ WithinDistance y ratZero e) with h | h
    · exact h
    · exfalso
      apply hbad
      refine ⟨N, hN, ?_⟩
      intro m hm hNm y hy
      rcases em (WithinDistance y ratZero e) with ht | ht
      · exact ht
      · exact (h ⟨m, hm, hNm, y, hy, ht⟩).elim
  obtain ⟨m, hm, hNm, y, hy, hyfar⟩ := hfar
  refine ⟨d, hd, hdp, N, hN, ?_⟩
  intro n hn hNn x r hx hr
  exact large_norm_of_close_to_large (sequenceValue_mem hq.1 hx) (sequenceValue_mem hq.1 hy)
    hd he hdouble hr hyfar (htail n m hn hm hNn hNm x y hx hy)

theorem eventuallySeparatedFromZero_of_ne_zero
    (em : ∀ p : Prop, p ∨ ¬ p) (a : RationalCauchySequence.{u})
    (h : CauchyQuotient.ofSequence a ≠ CauchyQuotient.zero) :
    EventuallySeparatedFromZero a.val := by
  apply eventuallySeparatedFromZero_of_not_converges em
    (TA_DEF_00111_mem_cauchySequences_iff.mp a.property)
  intro hc
  exact h ((CauchyQuotient.ofSequence_eq_zero_iff a).mpr hc)


/-- Recíproco racional con valor cero en la entrada cero. -/
def RatSafeInv (x y : ZFSet.{u}) : Prop :=
  RatInv x y ∨ (x = ratZero ∧ y = ratZero)

theorem ratInv_of_safeInv {x y : ZFSet.{u}} (hx : x ≠ ratZero) (h : RatSafeInv x y) :
    RatInv x y := by
  rcases h with hi | hz
  · exact hi
  · exact (hx hz.1).elim

private theorem safeInv_exists_unique (x : ZFSet.{u}) (hx : x ∈ rationalsTA) :
    ∃! y : ZFSet.{u}, y ∈ rationalsTA ∧ RatSafeInv x y := by
  have hz : x = ratZero ∨ x ≠ ratZero := by
    rcases TA_PRO_00172_rational_trichotomy hx ratZero_mem_rationalsTA with h | h | h
    · exact Or.inr h.2
    · exact Or.inl h
    · exact Or.inr (Ne.symm h.2)
  rcases hz with rfl | hn
  · refine ⟨ratZero, ⟨ratZero_mem_rationalsTA, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro y hy
    rcases hy.2 with hi | hz
    · exact ((mem_ratNonzeroTA_iff.mp (mem_ratInvGraph.mp hi).1).2 rfl).elim
    · exact hz.2
  · have hxNZ := mem_ratNonzeroTA_iff.mpr ⟨hx, hn⟩
    obtain ⟨y, hy, hi, _⟩ := exists_inverse_of_mem_ratNonzeroTA hxNZ
    exact ⟨y, ⟨(mem_ratNonzeroTA_iff.mp hy).1, Or.inl hi⟩,
      fun _ hz => RatInv_unique hxNZ (ratInv_of_safeInv hn hz.2) hi⟩

/-- Recíproco seguro punto a punto, definido por el grafo de la relación (§9.7.3). -/
def safeReciprocal (q : ZFSet.{u}) : ZFSet.{u} :=
  pointwiseUnary RatSafeInv q

theorem safeReciprocal_mem {q : ZFSet.{u}} (hq : q ∈ rationalSequences) :
    safeReciprocal q ∈ rationalSequences :=
  pointwiseUnary_mem safeInv_exists_unique hq

theorem safeReciprocal_value_iff {q n x y : ZFSet.{u}}
    (hq : q ∈ rationalSequences) (hn : n ∈ omegaTA)
    (hx : SequenceValue q n x) (hy : y ∈ rationalsTA) :
    SequenceValue (safeReciprocal q) n y ↔ RatSafeInv x y :=
  pointwiseUnary_value_iff hq hn hx hy

private theorem ne_zero_of_lt_abs {δ x r : ZFSet.{u}}
    (hδ : δ ∈ rationalsTA) (hδpos : RatLT ratZero δ)
    (hr : RatAbs x r) (hlt : RatLT δ r) : x ≠ ratZero := by
  intro hx
  have hr0 := (ratAbs_zero_iff hr).mpr hx
  rw [hr0] at hlt
  exact hδpos.2 (ratLE_antisymm ratZero_mem_rationalsTA hδ hδpos.1 hlt.1)

/-- En la cola separada de cero, el producto puntual tiene valor uno. -/
theorem eventually_mul_safeReciprocal_one {q : ZFSet.{u}}
    (hq : q ∈ rationalSequences) (hsep : EventuallySeparatedFromZero q) :
    ∃ N : ZFSet.{u}, N ∈ omegaTA ∧ ∀ n : ZFSet.{u}, n ∈ omegaTA → NatLETA N n →
      ∀ p : ZFSet.{u}, SequenceValue (seqMul q (safeReciprocal q)) n p → p = ratOne := by
  obtain ⟨δ, hδ, hδpos, N, hN, htail⟩ := hsep
  have hs := safeReciprocal_mem hq
  refine ⟨N, hN, ?_⟩
  intro n hn hNn p hp
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique hq hn
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hs hn
  obtain ⟨r, hr, _⟩ := ratAbs_exists_unique hxQ
  have hnz := ne_zero_of_lt_abs hδ hδpos hr (htail n hn hNn x r hx hr)
  have hi := ratInv_of_safeInv hnz ((safeReciprocal_value_iff hq hn hx hyQ).mp hy)
  have hmul := (seqMul_value_iff hq hs hn hx hy (sequenceValue_mem (seqMul_mem hq hs) hp)).mp hp
  exact RatMul_unique hxQ hyQ hmul (TA_PRO_00063_inverse_law
    (mem_ratNonzeroTA_iff.mpr ⟨hxQ, hnz⟩) hi).1

/-- La igualdad eventual a uno basta para la equivalencia del producto. -/
theorem mul_safeReciprocal_equivalent_one (a : RationalCauchySequence.{u})
    (hsep : EventuallySeparatedFromZero a.val)
    (hs : safeReciprocal a.val ∈ cauchySequences) :
    CauchyEquivalent (a.mul ⟨safeReciprocal a.val, hs⟩)
      (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA) := by
  change RationalConverges
    (seqSub (seqMul a.val (safeReciprocal a.val)) (constantSequence ratOne)) ratZero
  have ha := cauchySequences_subset a.property
  have hprod := seqMul_mem ha (safeReciprocal_mem ha)
  have hone := constantSequence_mem ratOne_mem_rationalsTA
  have hdiff := seqSub_mem hprod hone
  obtain ⟨N, hN, htail⟩ := eventually_mul_safeReciprocal_one ha hsep
  refine ⟨hdiff, ratZero_mem_rationalsTA, ?_⟩
  intro e _ hepos
  refine ⟨N, hN, ?_⟩
  intro n hn hNn z hz
  obtain ⟨p, ⟨hpQ, hp⟩, _⟩ := sequenceValue_exists_unique hprod hn
  have honeVal := (constantSequence_value_iff ratOne_mem_rationalsTA hn).mpr rfl
  have hsub := (seqSub_value_iff hprod hone hn hp honeVal (sequenceValue_mem hdiff hz)).mp hz
  have hz0 := (ratSub_zero_iff hpQ ratOne_mem_rationalsTA hsub).mpr (htail n hn hNn p hp)
  rw [hz0]
  exact withinDistance_self ratZero_mem_rationalsTA hepos

private theorem inverse_mul_unique {x i j : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hi : i ∈ rationalsTA) (hj : j ∈ rationalsTA)
    (hxi : RatMul x i ratOne) (hxj : RatMul x j ratOne) : i = j := by
  exact (ratMul_assoc hi hx hj (ratMul_comm_rel hx hi hxi)
    (ratMul_one_left_rel hj) hxj
    (ratMul_comm_rel ratOne_mem_rationalsTA hi (ratMul_one_left_rel hi))).symm

/-- Identidad relacional de la diferencia de dos inversos. -/
private theorem inverse_difference_identity {x y ix iy d p w : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hy : y ∈ rationalsTA)
    (hix : ix ∈ rationalsTA) (hiy : iy ∈ rationalsTA)
    (hxi : RatMul x ix ratOne) (hyi : RatMul y iy ratOne)
    (hd : RatSub y x d) (hp : RatMul ix iy p) (hw : RatMul d p w) : RatSub ix iy w := by
  have hdQ := ratSub_value_mem hd
  have hpQ := ratMul_value_mem hp
  have hwQ := ratMul_value_mem hw
  obtain ⟨xp, _, hxp⟩ := ratMul_exists hx hpQ
  have exp : iy = xp := ratMul_assoc hx hix hiy hxi (ratMul_one_left_rel hiy) hp hxp
  have hxP : RatMul x p iy := exp ▸ hxp
  obtain ⟨yp, _, hyp⟩ := ratMul_exists hy hpQ
  have eyp : ix = yp := ratMul_assoc hy hiy hix hyi (ratMul_one_left_rel hix)
    (ratMul_comm_rel hix hiy hp) hyp
  have hyP : RatMul y p ix := eyp ▸ hyp
  obtain ⟨s, _, hs⟩ := ratAdd_exists hwQ hiy
  have es := ratAdd_mul_right hdQ hx hpQ (ratSub_add_cancel hy hx hd) hyP hw hxP hs
  have hsum : RatAdd w iy ix := es ▸ hs
  exact (ratSub_iff_add hix hiy hwQ).mpr hsum

private theorem inverse_abs_bound {x ix d id a ai : ZFSet.{u}}
    (hx : x ∈ rationalsTA) (hd : d ∈ rationalsTA) (h0d : RatLT ratZero d)
    (hxi : RatInv x ix) (hdi : RatInv d id)
    (ha : RatAbs x a) (hai : RatAbs ix ai) (hda : RatLT d a) : RatLE ai id := by
  have haQ := (ratAbs_mem ha).2
  have haiQ := (ratAbs_mem hai).2
  have h0a := ratLT_of_lt_of_le_local ratZero_mem_rationalsTA hd haQ h0d hda.1
  have hxNZ := mem_ratNonzeroTA_iff.mpr ⟨hx, ne_zero_of_lt_abs hd h0d ha hda⟩
  have haNZ := mem_ratNonzeroTA_iff.mpr ⟨haQ, Ne.symm h0a.2⟩
  obtain ⟨ia, hiaNZ, hia, hAia, _⟩ := exists_inverse_of_mem_ratNonzeroTA haNZ
  have hiaQ := (mem_ratNonzeroTA_iff.mp hiaNZ).1
  obtain ⟨s, _, hs⟩ := ratMul_exists haQ haiQ
  have hAbs := ratAbs_mul_rel (TA_PRO_00063_inverse_law hxNZ hxi).1 ha hai hs
  obtain ⟨oneAbs, hOneAbs, _⟩ := ratAbs_exists_unique ratOne_mem_rationalsTA
  have hOneSelf : RatAbs (ratOne : ZFSet.{u}) ratOne := (ratAbs_of_nonnegative hOneAbs ratZero_lt_one.1) ▸ hOneAbs
  have es := ratAbs_unique hAbs hOneSelf
  have hprod : RatMul a ai ratOne := es ▸ hs
  have eai := inverse_mul_unique haQ haiQ hiaQ hprod hAia
  rw [eai]
  exact (positive_inv_le_iff hd haQ h0d h0a hdi hia).mpr hda.1

private theorem exists_inverse_tolerance {delta e : ZFSet.{u}}
    (hdelta : delta ∈ rationalsTA) (h0delta : RatLT ratZero delta)
    (he : e ∈ rationalsTA) (h0e : RatLT ratZero e) :
    ∃ eta : ZFSet.{u}, eta ∈ rationalsTA ∧ RatLT ratZero eta ∧
      ∀ {x y ix iy : ZFSet.{u}}, x ∈ rationalsTA → y ∈ rationalsTA →
        RatInv x ix → RatInv y iy →
        (∀ a, RatAbs x a → RatLT delta a) → (∀ a, RatAbs y a → RatLT delta a) →
        WithinDistance x y eta → WithinDistance ix iy e := by
  have hdNZ := mem_ratNonzeroTA_iff.mpr ⟨hdelta, Ne.symm h0delta.2⟩
  obtain ⟨id, hidNZ, hid, _, _⟩ := exists_inverse_of_mem_ratNonzeroTA hdNZ
  have hidQ := (mem_ratNonzeroTA_iff.mp hidNZ).1
  have h0id := TA_LEM_00020_clause6_positive_inverse hdelta hid h0delta
  obtain ⟨M, hM, hMM⟩ := ratMul_exists hidQ hidQ
  have h0M := TA_LEM_00020_clause5_positive_product hidQ hidQ hMM h0id h0id
  have hMNZ := mem_ratNonzeroTA_iff.mpr ⟨hM, Ne.symm h0M.2⟩
  obtain ⟨eta, heta, hetaDiv⟩ := ratDiv_exists he hMNZ
  have h0eta := ratDiv_positive he hM h0e h0M hetaDiv
  have hetaM := ratDiv_mul_denominator he hM h0M hetaDiv
  refine ⟨eta, heta, h0eta, ?_⟩
  intro x y ix iy hx hy hxinv hyinv hxLower hyLower hclose
  have hix := (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hxinv)).1
  have hiy := (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hyinv)).1
  obtain ⟨ax, hax, _⟩ := ratAbs_exists_unique hx
  obtain ⟨ay, hay, _⟩ := ratAbs_exists_unique hy
  have hxNZ := mem_ratNonzeroTA_iff.mpr ⟨hx, ne_zero_of_lt_abs hdelta h0delta hax (hxLower ax hax)⟩
  have hyNZ := mem_ratNonzeroTA_iff.mpr ⟨hy, ne_zero_of_lt_abs hdelta h0delta hay (hyLower ay hay)⟩
  obtain ⟨aix, haix, _⟩ := ratAbs_exists_unique hix
  obtain ⟨aiy, haiy, _⟩ := ratAbs_exists_unique hiy
  have haixQ := (ratAbs_mem haix).2
  have haiyQ := (ratAbs_mem haiy).2
  have hbx := inverse_abs_bound hx hdelta h0delta hxinv hid hax haix (hxLower ax hax)
  have hby := inverse_abs_bound hy hdelta h0delta hyinv hid hay haiy (hyLower ay hay)
  obtain ⟨p, hpQ, hp⟩ := ratMul_exists hix hiy
  obtain ⟨ap, hapQ, hap⟩ := ratMul_exists haixQ haiyQ
  obtain ⟨t, htQ, ht⟩ := ratMul_exists hidQ haiyQ
  have hapBound := ratLE_mul_nonnegative_compat haixQ hidQ haiyQ hbx (ratAbs_nonnegative haiy) hap ht
  have htBound := ratLE_mul_nonnegative_left_local haiyQ hidQ hidQ hby h0id.1 ht hMM
  have hapM := ratLE_trans hapQ htQ hM hapBound htBound
  have hAbsP := ratAbs_mul_rel hp haix haiy hap
  have hbound : ∀ a, RatAbs p a → RatLE a M := by
    intro a ha
    have ea := ratAbs_unique ha hAbsP
    exact ea.symm ▸ hapM
  obtain ⟨r, ⟨d, hd, hAbsD⟩, hsmall⟩ := withinDistance_symm hx hy hclose
  obtain ⟨w, hwQ, hw⟩ := ratMul_exists (ratSub_value_mem hd) hpQ
  have hdiff := inverse_difference_identity hx hy hix hiy
    (TA_PRO_00063_inverse_law hxNZ hxinv).1 (TA_PRO_00063_inverse_law hyNZ hyinv).1 hd hp hw
  obtain ⟨aw, hAbsW, hsmallW⟩ := ratAbs_mul_small hpQ hM h0M heta hetaM hbound hw hAbsD hsmall
  exact ⟨aw, ⟨w, hdiff, hAbsW⟩, hsmallW⟩

/-- El recíproco seguro de una sucesión de Cauchy separada de cero es de Cauchy (§9.7.4). -/
theorem safeReciprocal_mem_cauchySequences {q : ZFSet.{u}}
    (hq : q ∈ cauchySequences) (hsep : EventuallySeparatedFromZero q) :
    safeReciprocal q ∈ cauchySequences := by
  have hC := TA_DEF_00111_mem_cauchySequences_iff.mp hq
  have hsafe := safeReciprocal_mem hC.1
  obtain ⟨δ, hδ, hδpos, N₀, hN₀, hsepTail⟩ := hsep
  apply TA_DEF_00111_mem_cauchySequences_iff.mpr
  refine ⟨hsafe, ?_⟩
  intro e he hepos
  obtain ⟨d, hd, hdpos, htol⟩ := exists_inverse_tolerance hδ hδpos he hepos
  obtain ⟨N₁, hN₁, htail⟩ := hC.2 d hd hdpos
  obtain ⟨N, hN, hN₀N, hN₁N⟩ := common_upper_index hN₀ hN₁
  refine ⟨N, hN, ?_⟩
  intro m n hm hn hNm hNn ix iy hix hiy
  obtain ⟨x, ⟨hxQ, hx⟩, _⟩ := sequenceValue_exists_unique hC.1 hm
  obtain ⟨y, ⟨hyQ, hy⟩, _⟩ := sequenceValue_exists_unique hC.1 hn
  have hxLower := fun r hr => hsepTail m hm (tail_index_trans hN₀N hNm) x r hx hr
  have hyLower := fun r hr => hsepTail n hn (tail_index_trans hN₀N hNn) y r hy hr
  obtain ⟨ax, hax, _⟩ := ratAbs_exists_unique hxQ
  obtain ⟨ay, hay, _⟩ := ratAbs_exists_unique hyQ
  have hixInv := ratInv_of_safeInv (ne_zero_of_lt_abs hδ hδpos hax (hxLower ax hax))
    ((safeReciprocal_value_iff hC.1 hm hx (sequenceValue_mem hsafe hix)).mp hix)
  have hiyInv := ratInv_of_safeInv (ne_zero_of_lt_abs hδ hδpos hay (hyLower ay hay))
    ((safeReciprocal_value_iff hC.1 hn hy (sequenceValue_mem hsafe hiy)).mp hiy)
  exact htol hxQ hyQ hixInv hiyInv hxLower hyLower
    (htail m n hm hn (tail_index_trans hN₁N hNm) (tail_index_trans hN₁N hNn) x y hx hy)

/-! ## Inverso en las clases no nulas -/

/-- El recíproco seguro de un representante de una clase no nula es de Cauchy. -/
def RationalCauchySequence.reciprocal (em : ∀ p : Prop, p ∨ ¬p)
    (a : RationalCauchySequence.{u}) (ha : CauchyQuotient.ofSequence a ≠ CauchyQuotient.zero) :
    RationalCauchySequence.{u} :=
  ⟨safeReciprocal a.val,
    safeReciprocal_mem_cauchySequences a.property (eventuallySeparatedFromZero_of_ne_zero em a ha)⟩

namespace CauchyQuotient

/-- Independencia algebraica de cualquier construcción de un inverso. -/
theorem inverse_unique {x y z : CauchyQuotient.{u}}
    (hy : x.mul y = one) (hz : x.mul z = one) : y = z := by
  calc
    y = y.mul one := (mul_one y).symm
    _ = y.mul (x.mul z) := congrArg (fun w => y.mul w) hz.symm
    _ = (y.mul x).mul z := (mul_assoc y x z).symm
    _ = (x.mul y).mul z := congrArg (fun w => w.mul z) (mul_comm y x)
    _ = one.mul z := congrArg (fun w => w.mul z) hy
    _ = z := one_mul z

private theorem mul_ofSequence_reciprocal (em : ∀ p : Prop, p ∨ ¬p)
    (a : RationalCauchySequence.{u}) (ha : ofSequence a ≠ zero) :
    (ofSequence a).mul (ofSequence (a.reciprocal em ha)) = one := by
  rw [mul_ofSequence]
  change ofSequence (a.mul (a.reciprocal em ha)) =
    ofSequence (RationalCauchySequence.constant ratOne ratOne_mem_rationalsTA)
  exact ofSequence_eq_iff.mpr (mul_safeReciprocal_equivalent_one a
    (eventuallySeparatedFromZero_of_ne_zero em a ha) (a.reciprocal em ha).property)

/-- Cada clase no nula tiene un único inverso bilateral, también no nulo (§9.7.6). -/
theorem inverse_exists_unique (em : ∀ p : Prop, p ∨ ¬p) {x : CauchyQuotient.{u}}
    (hx : x ≠ zero) : ∃! y : CauchyQuotient.{u}, y ≠ zero ∧ x.mul y = one ∧ y.mul x = one := by
  obtain ⟨a, rfl⟩ := ofSequence_surjective x
  let y := ofSequence (a.reciprocal em hx)
  have hxy : (ofSequence a).mul y = one := mul_ofSequence_reciprocal em a hx
  have hy : y ≠ zero := by
    intro h
    rw [h, mul_zero] at hxy
    exact zero_ne_one hxy
  exact ⟨y, ⟨hy, hxy, (mul_comm y (ofSequence a)).trans hxy⟩,
    fun z hz => inverse_unique hz.2.1 hxy⟩

/-- Conjunto de clases no nulas, formado por separación (§9.7.5). -/
def nonzeroTA : ZFSet.{u} :=
  ZFSet.sep (fun x => x ≠ (zero : CauchyQuotient.{u}).val) cauchyQuotientTA

theorem mem_nonzeroTA_iff {x : ZFSet.{u}} :
    x ∈ nonzeroTA ↔ x ∈ cauchyQuotientTA ∧ x ≠ (zero : CauchyQuotient.{u}).val :=
  ZFSet.mem_sep

/-- Elementos del conjunto de clases no nulas. -/
abbrev Nonzero := {x : ZFSet.{u} // x ∈ nonzeroTA}

def Nonzero.toClass (x : Nonzero.{u}) : CauchyQuotient.{u} :=
  ⟨x.val, (mem_nonzeroTA_iff.mp x.property).1⟩

theorem Nonzero.toClass_ne_zero (x : Nonzero.{u}) : x.toClass ≠ zero := by
  intro h
  exact (mem_nonzeroTA_iff.mp x.property).2 (congrArg Subtype.val h)

def Nonzero.ofClass (x : CauchyQuotient.{u}) (hx : x ≠ zero) : Nonzero.{u} :=
  ⟨x.val, mem_nonzeroTA_iff.mpr ⟨x.property, fun h => hx (Subtype.ext h)⟩⟩

private theorem nonzero_inverse_exists (em : ∀ p : Prop, p ∨ ¬p) (x : Nonzero.{u}) :
    ∃ y : Nonzero.{u}, x.toClass.mul y.toClass = one := by
  obtain ⟨y, ⟨hy, hxy, _⟩, _⟩ := inverse_exists_unique em x.toClass_ne_zero
  exact ⟨Nonzero.ofClass y hy, hxy⟩

private def invOutputs (x : Nonzero.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ y : Nonzero.{u}, z = y.val ∧ x.toClass.mul y.toClass = one)
    nonzeroTA

private theorem invOutputs_eq_singleton {x y : Nonzero.{u}}
    (hy : x.toClass.mul y.toClass = one) : invOutputs x = {y.val} := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, y', rfl, hy'⟩ := ZFSet.mem_sep.mp hz
    exact ZFSet.mem_singleton.mpr
      (congrArg (fun z : CauchyQuotient.{u} => z.val) (inverse_unique hy' hy))
  · intro hz
    obtain rfl := ZFSet.mem_singleton.mp hz
    exact ZFSet.mem_sep.mpr ⟨y.property, y, rfl, hy⟩

private theorem invValue_eq {x y : Nonzero.{u}}
    (hy : x.toClass.mul y.toClass = one) : (invOutputs x).sUnion = y.val := by
  rw [invOutputs_eq_singleton hy, ZFSet.sUnion_singleton]

/-- Inverso definido por la única solución de la ecuación del producto (§9.7.7). -/
def inv (em : ∀ p : Prop, p ∨ ¬p) (x : Nonzero.{u}) : Nonzero.{u} :=
  ⟨(invOutputs x).sUnion, by
    obtain ⟨y, hy⟩ := nonzero_inverse_exists em x
    rw [invValue_eq hy]
    exact y.property⟩

/-- Ley bilateral del inverso multiplicativo (§9.7.9). -/
theorem inverse_law (em : ∀ p : Prop, p ∨ ¬p) (x : Nonzero.{u}) :
    x.toClass.mul (inv em x).toClass = one ∧ (inv em x).toClass.mul x.toClass = one := by
  obtain ⟨y, hy⟩ := nonzero_inverse_exists em x
  have h : inv em x = y := Subtype.ext (invValue_eq hy)
  rw [h]
  exact ⟨hy, (mul_comm y.toClass x.toClass).trans hy⟩

/-- El inverso coincide con la clase del recíproco seguro de cualquier representante. -/
theorem inv_ofSequence (em : ∀ p : Prop, p ∨ ¬p)
    (a : RationalCauchySequence.{u}) (ha : ofSequence a ≠ zero) :
    (inv em (Nonzero.ofClass (ofSequence a) ha)).toClass = ofSequence (a.reciprocal em ha) :=
  inverse_unique (inverse_law em (Nonzero.ofClass (ofSequence a) ha)).1
    (mul_ofSequence_reciprocal em a ha)

/-- §9.7.10. Paquete de cuerpo, con tercero excluido como hipótesis de la separación. -/
theorem field_package (em : ∀ p : Prop, p ∨ ¬p) :
    CommutativeRingLaws.{u} ∧ (zero : CauchyQuotient.{u}) ≠ one ∧
      ∀ x : CauchyQuotient.{u}, x ≠ zero →
        ∃ y : CauchyQuotient.{u}, y ≠ zero ∧ x.mul y = one ∧ y.mul x = one :=
  ⟨commutative_ring_package, zero_ne_one, fun _ hx => (inverse_exists_unique em hx).exists⟩

end CauchyQuotient

end TratadoAnalisis.Cauchy
