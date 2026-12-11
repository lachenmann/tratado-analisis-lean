import TratadoAnalisis.Abstract.AbsoluteValue
import TratadoAnalisis.Abstract.PrimeGridCofinality0009
import TratadoAnalisis.Foundations.FunctionSpace

/-!
# Puentes de álgebra y orden del capítulo 4

Los valores de las operaciones son testigos en el portador conjuntista.
La densidad del orden se demuestra en cualquier cuerpo ordenado.
-/

namespace TratadoAnalisis.AbstractCompleteness.Chapter04Field

universe u

open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.AbstractCompleteness.Density0009
open TratadoAnalisis.AbstractCompleteness.AbsoluteValue
open TratadoAnalisis.Dedekind.FieldPredicates
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

private theorem product_commutes
    (h : IsFieldFoundational F zero one add mul)
    {x y p : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) (hp : mul x y p) :
    mul y x p := by
  obtain ⟨q, ⟨_, hq⟩, _⟩ := h.2.1 y hy x hx
  have e := h.2.2.2.2.1 x y p q hx hy hp hq
  exact e.symm ▸ hq

/-- §4.1.2. Absorción bilateral del cero en un cuerpo. -/
theorem field_mul_zero_bilateral
    (h : IsFieldFoundational F zero one add mul)
    {x : ZFSet.{u}} (hx : x ∈ F) : mul x zero zero ∧ mul zero x zero := by
  obtain ⟨p, ⟨hp, hm⟩, _⟩ := h.2.1 x hx zero h.1.2.1
  have e := rel_mul_zero_manual F zero one add mul h x p hx hp hm
  have hz : mul x zero zero := e ▸ hm
  exact ⟨hz, product_commutes h hx h.1.2.1 hz⟩

/-- §4.1.2. Negar un factor izquierdo niega el producto. -/
theorem field_mul_opposite_left
    (h : IsFieldFoundational F zero one add mul)
    {x nx y p np : ZFSet.{u}} (hneg : IsAdditiveOpposite F zero add x nx)
    (hy : y ∈ F) (hp : p ∈ F) (hnp : np ∈ F) (hm : mul x y p) (hnm : mul nx y np) :
    IsAdditiveOpposite F zero add p np :=
  rel_mul_opposite_right_manual F zero one add mul h y x nx p np
    hy hneg.1 hneg.2.1 hp hnp hneg
    (product_commutes h hneg.1 hy hm) (product_commutes h hneg.2.1 hy hnm)

/-- §4.1.2. Negar ambos factores deja el producto igual. -/
theorem field_mul_opposites_eq
    (h : IsFieldFoundational F zero one add mul)
    {x nx y ny p q : ZFSet.{u}}
    (hnx : IsAdditiveOpposite F zero add x nx)
    (hny : IsAdditiveOpposite F zero add y ny)
    (hp : p ∈ F) (hq : q ∈ F) (hm : mul x y p) (hnm : mul nx ny q) : q = p := by
  obtain ⟨t, ⟨ht, hnt⟩, _⟩ := h.2.1 nx hnx.2.1 y hny.1
  have hpt := field_mul_opposite_left h hnx hny.1 hp ht hm hnt
  have htq := rel_mul_opposite_right_manual F zero one add mul h nx y ny t q
    hnx.2.1 hny.1 hny.2.1 ht hq hny hnt hnm
  exact rel_add_cancel_left_manual F zero add h.1 t q p zero ht hq hp h.1.2.1
    htq.2.2.1 hpt.2.2.2

/-- §4.1.2. Cancelación por un factor izquierdo no nulo. -/
theorem field_mul_left_cancel_nonzero
    (h : IsFieldFoundational F zero one add mul)
    {r x y rx ry : ZFSet.{u}} (hr : r ∈ F) (hx : x ∈ F) (hy : y ∈ F)
    (hrx : rx ∈ F) (hry : ry ∈ F) (hne : r ≠ zero)
    (hmx : mul r x rx) (hmy : mul r y ry) (he : rx = ry) : x = y :=
  rel_mul_right_cancel_nonzero_manual F zero one add mul h x y r rx ry
    hx hy hr hrx hry hne (product_commutes h hr hx hmx) (product_commutes h hr hy hmy) he

/-- §4.1.2. La formulación disyuntiva usa el tercero excluido explícito. -/
theorem field_mul_eq_zero_or (em : ∀ p : Prop, p ∨ ¬ p)
    (h : IsFieldFoundational F zero one add mul)
    {x y : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) (hm : mul x y zero) :
    x = zero ∨ y = zero := by
  rcases em (x = zero) with ex | hnx
  · exact Or.inl ex
  · have hz := h.1.2.1
    exact Or.inr (field_mul_left_cancel_nonzero h hx hy hz hz hz hnx
      hm (field_mul_zero_bilateral h hx).1 rfl)

/-- §4.1.3. Relación entre el orden y el signo de la diferencia. -/
theorem difference_nonnegative_iff
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y nx d : ZFSet.{u}} (hnx : IsAdditiveOpposite F zero add x nx)
    (hy : y ∈ F) (hd : d ∈ F) (hsub : add y nx d) :
    le x y ↔ le zero d :=
  ⟨fun hxy => h.2.2.1 x y nx zero d hnx.1 hy hnx.2.1 hxy hnx.2.2.1 hsub,
    rel_add_reflect_le_manual F zero one add mul le x y nx zero d h
      hnx.1 hy hnx.2.1 h.1.1.2.1 hd hnx.2.2.1 hsub⟩

/-- §4.1.3. El opuesto invierte y refleja el orden. -/
theorem opposite_reverses_le_iff
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y nx ny : ZFSet.{u}} (hnx : IsAdditiveOpposite F zero add x nx)
    (hny : IsAdditiveOpposite F zero add y ny) : le x y ↔ le ny nx :=
  ⟨fun hxy => opposite_reverses_le_manual F zero one add mul le x y nx ny h hxy hnx hny,
    fun hnyx => opposite_reverses_le_manual F zero one add mul le ny nx y x h hnyx
      (opposite_symm_manual F zero add y ny hny) (opposite_symm_manual F zero add x nx hnx)⟩

/-- §4.1.3. Un cuadrado es no negativo por comparabilidad con cero. -/
theorem square_nonnegative
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x q : ZFSet.{u}} (hx : x ∈ F) (hq : q ∈ F) (hm : mul x x q) : le zero q := by
  have hz := h.1.1.2.1
  rcases h.2.1.2.2.2 zero x hz hx with hpos | hneg
  · exact h.2.2.2 x x q hx hx hpos hpos hm
  · obtain ⟨nx, hnx, hxnx, hnxx⟩ := h.1.1.2.2.2.2.2 x hx
    have hn : IsAdditiveOpposite F zero add x nx := ⟨hx, hnx, hxnx, hnxx⟩
    have hnxpos := (opposite_reverses_le_iff h hn (zero_opposite h)).mp hneg
    obtain ⟨p, ⟨hp, hm'⟩, _⟩ := h.1.2.1 nx hnx nx hnx
    rw [← field_mul_opposites_eq h.1 hn hn hq hp hm hm']
    exact h.2.2.2 nx nx p hnx hnx hnxpos hnxpos hm'

/-- §4.1.3. La traslación preserva y refleja el orden estricto. -/
theorem add_right_strict_iff
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y z xz yz : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hxz : xz ∈ F) (hyz : yz ∈ F) (hsx : add x z xz) (hsy : add y z yz) :
    StrictFromLeManual le x y ↔ StrictFromLeManual le xz yz := by
  refine ⟨fun hxy => rel_add_right_strict_mono_manual F zero one add mul le h x y z xz yz
    hx hy hz hxz hyz hxy hsx hsy, fun hyx => ⟨?_, ?_⟩⟩
  · exact rel_add_reflect_le_manual F zero one add mul le x y z xz yz h
      hx hy hz hxz hyz hsx hsy hyx.1
  · rintro rfl
    obtain ⟨_, _, hu⟩ := h.1.1.1 x hx z hz
    exact hyx.2 ((hu xz ⟨hxz, hsx⟩).trans (hu yz ⟨hyz, hsy⟩).symm)

private theorem product_right_inverse
    (h : IsFieldFoundational F zero one add mul)
    {x r ir xr : ZFSet.{u}} (hx : x ∈ F) (hr : r ∈ F) (hir : ir ∈ F)
    (hxr : xr ∈ F) (hm : mul x r xr) (hi : mul r ir one) : mul xr ir x := by
  obtain ⟨v, ⟨_, hv⟩, _⟩ := h.2.1 xr hxr ir hir
  have e := h.2.2.2.1 x r ir xr v one x hx hr hir hm hv hi
    (h.2.2.2.2.2.1 x hx).1
  exact e ▸ hv

/-- §4.1.3. El producto por un factor positivo preserva y refleja el orden estricto. -/
theorem mul_right_strict_iff_of_positive
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y r xr yr : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) (hr : r ∈ F)
    (hxr : xr ∈ F) (hyr : yr ∈ F) (hpos : StrictFromLeManual le zero r)
    (hmx : mul x r xr) (hmy : mul y r yr) :
    StrictFromLeManual le x y ↔ StrictFromLeManual le xr yr := by
  refine ⟨fun hxy => rel_mul_right_strict_mono_positive_manual
    F zero one add mul le h x y r xr yr hx hy hr hxr hyr hxy hpos hmx hmy, ?_⟩
  intro hxryr
  obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := h.1
  obtain ⟨ir, hir, hi, _⟩ := hinv r hr (Ne.symm hpos.2)
  have hipos := rel_inverse_positive_manual F zero one add mul le h r ir hr hir hpos hi
  exact rel_mul_right_strict_mono_positive_manual F zero one add mul le h xr yr ir x y
    hxr hyr hir hx hy hxryr hipos
    (product_right_inverse h.1 hx hr hir hxr hmx hi) (product_right_inverse h.1 hy hr hir hyr hmy hi)

/-- §4.1.5. El triple cuyo grafo es la construcción histórica por recursión. -/
def canonicalNumeralTriple (F zero one : ZFSet.{u})
    (add : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  functionTriple omegaTA F (CanonicalNumeralGraphManual F zero one add)

theorem canonicalNumeralTriple_value_iff_graph {n x : ZFSet.{u}} :
    FunctionValue omegaTA F (canonicalNumeralTriple F zero one add) n x ↔
      ZFSet.pair n x ∈ CanonicalNumeralGraphManual F zero one add :=
  functionValue_iff_graph rfl

/-- §4.1.5. Las dos ecuaciones determinan un único triple funcional. -/
theorem canonicalNumeralTriple_exists_unique
    (h : IsFieldFoundational F zero one add mul) :
    ∃! f : ZFSet.{u}, IsFunctionTriple omegaTA F f ∧
      FunctionValue omegaTA F f (∅ : ZFSet.{u}) zero ∧
      ∀ n ∈ omegaTA, ∀ x y : ZFSet.{u}, FunctionValue omegaTA F f n x →
        y ∈ F → add x one y → FunctionValue omegaTA F f (succ n) y := by
  have hz := h.1.2.1
  have ho := h.2.2.1
  obtain ⟨hf, hf0, hfs⟩ := canonicalNumeralGraph_satisfies_manual F zero one add hz ho h.1.1
  refine ⟨canonicalNumeralTriple F zero one add,
    ⟨⟨_, rfl, hf⟩, canonicalNumeralTriple_value_iff_graph.mpr hf0, ?_⟩, ?_⟩
  · intro n hn x y hnx hy hs
    have hg := canonicalNumeralTriple_value_iff_graph.mp hnx
    exact canonicalNumeralTriple_value_iff_graph.mpr
      (hfs n x y hn hg (funcFoundational_value_mem hf hg) hy hs)
  · rintro f ⟨⟨G, he, hG⟩, h0, hs⟩
    have hcan : IsCanonicalNumeralGraphManual F zero one add G := by
      refine ⟨hG, (functionValue_iff_graph he).mp h0, ?_⟩
      intro n x y hn hx _ hy hxy
      exact (functionValue_iff_graph he).mp (hs n hn x y
        ((functionValue_iff_graph he).mpr hx) hy hxy)
    have hEq := canonicalNumeralGraph_unique_manual F zero one add hz ho h.1.1 G hcan
    exact he.trans (congrArg (functionTriple omegaTA F) hEq)

private theorem mul_two_is_double
    (h : IsFieldFoundational F zero one add mul)
    {x two xx q : ZFSet.{u}} (hx : x ∈ F)
    (htwo : add one one two) (hxx : add x x xx) (hm : mul x two q) : q = xx := by
  have hone := h.2.2.1
  have hu := (h.2.2.2.2.2.1 x hx).1
  exact h.2.2.2.2.2.2.1.1 x one one two q x x xx hx hone hone htwo hm hu hu hxx

/-- §4.1.11. El punto medio da un testigo en cualquier cuerpo ordenado. -/
theorem orderedField_dense
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : StrictFromLeManual le x y) :
    ∃ m ∈ F, StrictFromLeManual le x m ∧ StrictFromLeManual le m y := by
  have hA := h.1.1.1
  have hM := h.1.2.1
  have hz := h.1.1.2.1
  have hone := h.1.2.2.1
  obtain ⟨two, ⟨htwo, h11⟩, _⟩ := hA one hone one hone
  have h12 := rel_add_right_strict_mono_manual F zero one add mul le h
    zero one one one two hz hone hone hone htwo
    (ordered_zero_lt_one_manual F zero one add mul le h)
    (h.1.1.2.2.2.2.1 one hone).2 h11
  have htwoPos : StrictFromLeManual le zero two :=
    ⟨h.2.1.2.2.1 zero one two hz hone htwo
        (ordered_zero_le_one_manual F zero one add mul le h) h12.1,
      fun e => (one_not_le_zero_manual F zero one add mul le h) (e.symm ▸ h12.1)⟩
  obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := h.1
  obtain ⟨itwo, hitwo, hInv, _⟩ := hinv two htwo (Ne.symm htwoPos.2)
  have hiPos := rel_inverse_positive_manual F zero one add mul le h two itwo htwo hitwo htwoPos hInv
  obtain ⟨xx, ⟨hxx, hxxAdd⟩, _⟩ := hA x hx x hx
  obtain ⟨xy, ⟨hxyF, hxyAdd⟩, _⟩ := hA x hx y hy
  obtain ⟨yy, ⟨hyy, hyyAdd⟩, _⟩ := hA y hy y hy
  obtain ⟨m, ⟨hm, hmid⟩, _⟩ := hM xy hxyF itwo hitwo
  obtain ⟨x2, ⟨hx2, hx2Mul⟩, _⟩ := hM x hx two htwo
  obtain ⟨y2, ⟨hy2, hy2Mul⟩, _⟩ := hM y hy two htwo
  have eX := mul_two_is_double h.1 hx h11 hxxAdd hx2Mul
  have eY := mul_two_is_double h.1 hy h11 hyyAdd hy2Mul
  have hL := rel_add_left_strict_mono_manual F zero one add mul le h
    x y x xx xy hx hy hx hxx hxyF hxy hxxAdd hxyAdd
  have hR := rel_add_right_strict_mono_manual F zero one add mul le h
    x y y xy yy hx hy hy hxyF hyy hxy hxyAdd hyyAdd
  exact ⟨m, hm,
    rel_mul_right_strict_mono_positive_manual F zero one add mul le h x2 xy itwo x m
      hx2 hxyF hitwo hx hm (eX.symm ▸ hL) hiPos
      (product_right_inverse h.1 hx htwo hitwo hx2 hx2Mul hInv) hmid,
    rel_mul_right_strict_mono_positive_manual F zero one add mul le h xy y2 itwo m y
      hxyF hy2 hitwo hm hy (eY.symm ▸ hR) hiPos hmid
      (product_right_inverse h.1 hy htwo hitwo hy2 hy2Mul hInv)⟩

/-- §4.1.7. El portador de un subcuerpo satisface las leyes de cuerpo con las relaciones restringidas. -/
theorem subfield_isField {K : ZFSet.{u}}
    (hK : IsSubfieldRelationalManual F K zero one add mul) :
    IsFieldFoundational K zero one add mul := by
  obtain ⟨hF, hsub, hz, hone, hAddK, hMulK, hNegK, hInvK⟩ := hK
  obtain ⟨hG, hM, _, hMa, hMc, hMu, hDist, hne, _⟩ := hF
  obtain ⟨hA, _, hAa, hAc, hAu, _⟩ := hG
  have hrestrict {op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
      (htot : IsBinaryOperationFoundational F op)
      (hclosed : ∀ x y : ZFSet.{u}, x ∈ K → y ∈ K → ∃ z ∈ K, op x y z) :
      IsBinaryOperationFoundational K op := by
    intro x hx y hy
    obtain ⟨z, hzK, hxy⟩ := hclosed x y hx hy
    obtain ⟨_, _, hu⟩ := htot x (hsub hx) y (hsub hy)
    exact ⟨z, ⟨hzK, hxy⟩, fun w hw =>
      (hu w ⟨hsub hw.1, hw.2⟩).trans (hu z ⟨hsub hzK, hxy⟩).symm⟩
  refine ⟨⟨hrestrict hA hAddK, hz, ?_, ?_, ?_, hNegK⟩,
    hrestrict hM hMulK, hone, ?_, ?_, ?_, ⟨?_, ?_⟩, hne, hInvK⟩
  · intro _ _ _ _ _ _ _ hx hy hz'
    exact hAa _ _ _ _ _ _ _ (hsub hx) (hsub hy) (hsub hz')
  · intro _ _ _ _ hx hy
    exact hAc _ _ _ _ (hsub hx) (hsub hy)
  · intro _ hx
    exact hAu _ (hsub hx)
  · intro _ _ _ _ _ _ _ hx hy hz'
    exact hMa _ _ _ _ _ _ _ (hsub hx) (hsub hy) (hsub hz')
  · intro _ _ _ _ hx hy
    exact hMc _ _ _ _ (hsub hx) (hsub hy)
  · intro _ hx
    exact hMu _ (hsub hx)
  · intro _ _ _ _ _ _ _ _ hx hy hz'
    exact hDist.1 _ _ _ _ _ _ _ _ (hsub hx) (hsub hy) (hsub hz')
  · intro _ _ _ _ _ _ _ _ hx hy hz'
    exact hDist.2 _ _ _ _ _ _ _ _ (hsub hx) (hsub hy) (hsub hz')

end TratadoAnalisis.AbstractCompleteness.Chapter04Field
