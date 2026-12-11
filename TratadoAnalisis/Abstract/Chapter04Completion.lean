import TratadoAnalisis.Abstract.PrimeDensityClosure0009
import TratadoAnalisis.Foundations.FunctionImage
import TratadoAnalisis.Foundations.FunctionInverse

/-!
# Incrustaciones y completaciones ordenadas

§§4.8.1–3. La evaluación relacional del triple suministra los valores, sin
un mapa auxiliar de Lean ni una selección global de preimágenes.
-/

namespace TratadoAnalisis.AbstractCompleteness.Chapter04Completion

universe u

open TratadoAnalisis.AbstractCompleteness.Density0009
open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates
open TratadoAnalisis.Foundations.FunctionImage
open TratadoAnalisis.Foundations.FunctionInverse
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.OrderDefinition

/-- §4.8.1. Incrustación de cuerpos ordenados como triple conjuntista. -/
def IsOrderedFieldEmbeddingTriple (F E zeroF oneF zeroE oneE : ZFSet.{u})
    (addF mulF addE mulE : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (leF leE : ZFSet.{u} → ZFSet.{u} → Prop) (f : ZFSet.{u}) : Prop :=
  IsOrderedFieldFoundational F zeroF oneF addF mulF leF ∧
  IsOrderedFieldFoundational E zeroE oneE addE mulE leE ∧
  InjectiveTriple F E f ∧
  FunctionValue F E f zeroF zeroE ∧ FunctionValue F E f oneF oneE ∧
  (∀ {a b c x y z}, FunctionValue F E f a x → FunctionValue F E f b y →
    FunctionValue F E f c z → addF a b c → addE x y z) ∧
  (∀ {a b c x y z}, FunctionValue F E f a x → FunctionValue F E f b y →
    FunctionValue F E f c z → mulF a b c → mulE x y z) ∧
  (∀ {a b x y}, FunctionValue F E f a x → FunctionValue F E f b y → (leF a b ↔ leE x y))

/-- La incrustación histórica satisface las leyes relacionales sobre el mismo triple. -/
theorem orderedFieldEmbeddingTriple_of_existing
    {F E zeroF oneF zeroE oneE : ZFSet.{u}}
    {addF mulF addE mulE : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {leF leE : ZFSet.{u} → ZFSet.{u} → Prop} {ι : ZFSet.{u} → ZFSet.{u}}
    {G f : ZFSet.{u}}
    (hf : IsOrderedFieldEmbeddingFoundational
      F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE ι G f) :
    IsOrderedFieldEmbeddingTriple
      F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE f := by
  have hG := embedding_graph_isFunc_manual F E zeroF oneF zeroE oneE
    addF mulF addE mulE leF leE ι G f hf
  obtain ⟨hF, hE, htr, hfunc, hmap, hinj, hzero, hone, hadd, hmul, hle⟩ := hf
  have align {a x : ZFSet.{u}} (hv : FunctionValue F E f a x) : a ∈ F ∧ ι a = x := by
    have hp := (functionValue_iff_graph htr).mp hv
    obtain ⟨a', ha', x', _, heq⟩ := hG.1 _ hp
    have ha : a ∈ F := (ZFSet.pair_injective heq).1.symm ▸ ha'
    exact ⟨ha, funcFoundational_pair_value_unique hG ha (hmap a ha) hp⟩
  refine ⟨hF, hE, ⟨hfunc, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x ha hb
    obtain ⟨haF, hax⟩ := align ha
    obtain ⟨hbF, hbx⟩ := align hb
    exact hinj a b haF hbF (hax.trans hbx.symm)
  · exact (functionValue_iff_graph htr).mpr (hzero ▸ hmap zeroF hF.1.1.2.1)
  · exact (functionValue_iff_graph htr).mpr (hone ▸ hmap oneF hF.1.2.2.1)
  · intro a b c x y z ha hb hc hop
    obtain ⟨haF, rfl⟩ := align ha
    obtain ⟨hbF, rfl⟩ := align hb
    obtain ⟨hcF, rfl⟩ := align hc
    exact hadd a b c haF hbF hcF hop
  · intro a b c x y z ha hb hc hop
    obtain ⟨haF, rfl⟩ := align ha
    obtain ⟨hbF, rfl⟩ := align hb
    obtain ⟨hcF, rfl⟩ := align hc
    exact hmul a b c haF hbF hcF hop
  · intro a b x y ha hb
    obtain ⟨haF, rfl⟩ := align ha
    obtain ⟨hbF, rfl⟩ := align hb
    exact hle a b haF hbF

/-- §4.8.2. La completitud y la incrustación caracterizan una completación. -/
def IsRationalOrderedCompletion (E zero one : ZFSet.{u})
    (add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (le : ZFSet.{u} → ZFSet.{u} → Prop) (f : ZFSet.{u}) : Prop :=
  IsCompleteOrderedFieldFoundational E zero one add mul le ∧
    IsOrderedFieldEmbeddingTriple rationalsTA E ratZero ratOne zero one
      RatAdd RatMul add mul RatLE le f

/-- La imagen directa de una incrustación de cuerpos es un subcuerpo. -/
theorem orderedFieldEmbedding_image_isSubfield
    {F E zeroF oneF zeroE oneE : ZFSet.{u}}
    {addF mulF addE mulE : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {leF leE : ZFSet.{u} → ZFSet.{u} → Prop} {f : ZFSet.{u}}
    (hf : IsOrderedFieldEmbeddingTriple
      F E zeroF oneF zeroE oneE addF mulF addE mulE leF leE f) :
    IsSubfieldRelationalManual E (functionImage F E f F) zeroE oneE addE mulE := by
  obtain ⟨hF, hE, hfun, hzero, hone, hadd, hmul, _⟩ := hf
  have hfm := TA_PRO_00014_mem_functionSpace_iff.mpr hfun.1
  let K := functionImage F E f F
  have memK {a x : ZFSet.{u}} (ha : a ∈ F) (hx : FunctionValue F E f a x) : x ∈ K :=
    mem_functionImage_iff.mpr ⟨functionValue_mem hfm hx, a, ha, hx⟩
  have liftValue {a : ZFSet.{u}} (ha : a ∈ F) :
      ∃ x ∈ K, FunctionValue F E f a x := by
    obtain ⟨x, ⟨_, hax⟩, _⟩ := functionValue_exists_unique hfm ha
    exact ⟨x, memK ha hax, hax⟩
  rcases hF.1 with ⟨haF, hmF, honeF, _, _, _, _, _, hinvF⟩
  rcases haF with ⟨haddF, hzeroF, _, _, _, hnegF⟩
  refine ⟨hE.1, fun _ hx => (mem_functionImage_iff.mp hx).1,
    memK hzeroF hzero, memK honeF hone, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨_, a, ha, hax⟩ := mem_functionImage_iff.mp hx
    obtain ⟨_, b, hb, hby⟩ := mem_functionImage_iff.mp hy
    obtain ⟨c, ⟨hc, habc⟩, _⟩ := haddF a ha b hb
    obtain ⟨z, hz, hcz⟩ := liftValue hc
    exact ⟨z, hz, hadd hax hby hcz habc⟩
  · intro x y hx hy
    obtain ⟨_, a, ha, hax⟩ := mem_functionImage_iff.mp hx
    obtain ⟨_, b, hb, hby⟩ := mem_functionImage_iff.mp hy
    obtain ⟨c, ⟨hc, habc⟩, _⟩ := hmF a ha b hb
    obtain ⟨z, hz, hcz⟩ := liftValue hc
    exact ⟨z, hz, hmul hax hby hcz habc⟩
  · intro x hx
    obtain ⟨_, a, ha, hax⟩ := mem_functionImage_iff.mp hx
    obtain ⟨na, hna, hA, hB⟩ := hnegF a ha
    obtain ⟨nx, hnx, hval⟩ := liftValue hna
    exact ⟨nx, hnx, hadd hax hval hzero hA, hadd hval hax hzero hB⟩
  · intro x hx hxne
    obtain ⟨_, a, ha, hax⟩ := mem_functionImage_iff.mp hx
    have hane : a ≠ zeroF := by
      rintro rfl
      exact hxne (functionValue_unique hfm hzeroF hax hzero)
    obtain ⟨ia, hia, hA, hB⟩ := hinvF a ha hane
    obtain ⟨ix, hix, hval⟩ := liftValue hia
    exact ⟨ix, hix, hmul hax hval hone hA, hmul hval hax hone hB⟩

/-- §4.8.3. La imagen racional de cualquier completación es densa. -/
theorem rationalOrderedCompletion_image_dense
    (em : ∀ p : Prop, p ∨ ¬p) {E zero one : ZFSet.{u}}
    {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {le : ZFSet.{u} → ZFSet.{u} → Prop} {f : ZFSet.{u}}
    (h : IsRationalOrderedCompletion E zero one add mul le f) :
    IsOrderDenseSubsetManual E (functionImage rationalsTA E f rationalsTA) le := by
  have hK := orderedFieldEmbedding_image_isSubfield h.2
  exact orderDense_mono_manual E (PrimeSubfieldCoreManual E zero one add mul)
    (functionImage rationalsTA E f rationalsTA) le
    (primeSubfieldCore_subset_subfield_manual E _ zero one add mul hK) hK.2.1
    (TA_THM_00036_prime_dense_complete_manual em E zero one add mul le h.1)

/-- La densidad da un racional y el valor de su evaluación entre los extremos. -/
theorem rationalOrderedCompletion_between
    (em : ∀ p : Prop, p ∨ ¬p) {E zero one : ZFSet.{u}}
    {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {le : ZFSet.{u} → ZFSet.{u} → Prop} {f x y : ZFSet.{u}}
    (h : IsRationalOrderedCompletion E zero one add mul le f)
    (hx : x ∈ E) (hy : y ∈ E) (hxy : StrictFromLeManual le x y) :
    ∃ q ∈ rationalsTA, ∃ z ∈ E, FunctionValue rationalsTA E f q z ∧
      StrictFromLeManual le x z ∧ StrictFromLeManual le z y := by
  obtain ⟨z, hz, hxz, hzy⟩ := (rationalOrderedCompletion_image_dense em h).2 x y hx hy hxy
  obtain ⟨hzE, q, hq, hval⟩ := mem_functionImage_iff.mp hz
  exact ⟨q, hq, z, hzE, hval, hxz, hzy⟩

end TratadoAnalisis.AbstractCompleteness.Chapter04Completion
