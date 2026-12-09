import TratadoAnalisis.Foundations.BinaryQuotient
import TratadoAnalisis.Integers.Multiplication

/-! Cotejo de TA-THM-00023 y de sus dos usos en el capítulo 2. -/

open TratadoAnalisis.Foundations.BinaryQuotient
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.RelationalFunctions
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Multiplication

universe u

/-- El enunciado exige un único triple entre todos los que cumplen la ecuación,
no meramente que el grafo separado tenga a lo sumo un valor. -/
example (A B ψ : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hR : EquivalenceOn A R)
    (hψ : IsFunctionTriple (cartesianProductFoundational A A) B ψ)
    (hcompat : RespectsBinaryQuotient A B R ψ) :
    ∃! g : ZFSet.{u},
      IsFunctionTriple (cartesianProductFoundational (quotientSet A R) (quotientSet A R)) B g ∧
      ∀ a b y : ZFSet.{u},
        FunctionValue (cartesianProductFoundational A A) B ψ (ZFSet.pair a b) y →
        FunctionValue
          (cartesianProductFoundational (quotientSet A R) (quotientSet A R)) B g
          (ZFSet.pair (classOf A R a) (classOf A R b)) y :=
  TA_THM_00023_binary_quotient A B R ψ hR hψ hcompat

private abbrev intPairs : ZFSet := cartesianProductFoundational intDomain intDomain
private abbrev classPairs : ZFSet := cartesianProductFoundational integersTA integersTA

private def repRule (op : ZFSet → ZFSet → ZFSet → Prop) (p z : ZFSet) : Prop :=
  ∃ a b r : ZFSet, p = ZFSet.pair a b ∧ r ∈ intDomain ∧ z = intClass r ∧ op a b r

private def repMap (op : ZFSet → ZFSet → ZFSet → Prop) : ZFSet :=
  functionOfRelation intPairs integersTA (repRule op)

private theorem repMap_value_iff {op : ZFSet → ZFSet → ZFSet → Prop} {a b z : ZFSet} :
    FunctionValue intPairs integersTA (repMap op) (ZFSet.pair a b) z ↔
      a ∈ intDomain ∧ b ∈ intDomain ∧ ∃ r ∈ intDomain, z = intClass r ∧ op a b r := by
  unfold repMap
  rw [functionOfRelation_value_iff, mem_cartesianProductFoundational]
  constructor
  · rintro ⟨⟨ha, hb⟩, _, a', b', r, he, hr, hz, ho⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    exact ⟨ha, hb, r, hr, hz, ho⟩
  · rintro ⟨ha, hb, r, hr, rfl, ho⟩
    exact ⟨⟨ha, hb⟩, intClass_mem_integersTA hr, a, b, r, rfl, hr, rfl, ho⟩

private theorem historical_operation_descends
    (op : ZFSet → ZFSet → ZFSet → Prop) (G : ZFSet)
    (htotal : ∀ {a b : ZFSet}, a ∈ intDomain → b ∈ intDomain →
      ∃! r : ZFSet, r ∈ intDomain ∧ op a b r)
    (hcongr : ∀ {a a' b b' r r' : ZFSet},
      a ∈ intDomain → a' ∈ intDomain → b ∈ intDomain → b' ∈ intDomain →
      intRel a a' → intRel b b' → op a b r → op a' b' r' → intRel r r')
    (hG : IsFuncFoundational classPairs integersTA G)
    (hgraph : ∀ {a b r : ZFSet}, a ∈ intDomain → b ∈ intDomain → r ∈ intDomain →
      op a b r → ZFSet.pair (ZFSet.pair (intClass a) (intClass b)) (intClass r) ∈ G) :
    functionTriple classPairs integersTA G =
      binaryQuotientLift intDomain integersTA intRel (repMap op) := by
  have hψ : IsFunctionTriple intPairs integersTA (repMap op) := by
    apply TA_PRO_00014_mem_functionSpace_iff.mp
    apply functionOfRelation_mem
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_cartesianProductFoundational_iff.mp hp
    obtain ⟨r, ⟨hr, ho⟩, hu⟩ := htotal ha hb
    refine ⟨intClass r, ⟨intClass_mem_integersTA hr, a, b, r, rfl, hr, rfl, ho⟩, ?_⟩
    rintro z ⟨_, a', b', r', he, hr', rfl, ho'⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective he
    rw [hu r' ⟨hr', ho'⟩]
  have hR : EquivalenceOn intDomain intRel :=
    ⟨intRel_refl, intRel_symm, intRel_trans⟩
  have hcompat : RespectsBinaryQuotient intDomain integersTA intRel (repMap op) := by
    intro a a' b b' y y' haRel hbRel hv hv'
    obtain ⟨ha, hb, r, hr, rfl, ho⟩ := repMap_value_iff.mp hv
    obtain ⟨ha', hb', r', hr', rfl, ho'⟩ := repMap_value_iff.mp hv'
    exact (TA_PRO_00038_intClass_eq_iff hr hr').mpr (hcongr ha ha' hb hb' haRel hbRel ho ho')
  have hEq := TA_THM_00023_binary_quotient intDomain integersTA intRel (repMap op)
    hR hψ hcompat
  obtain ⟨g, _, hu⟩ := hEq
  have hOld := hu _ ⟨⟨G, rfl, hG⟩, by
    intro a b y hv
    obtain ⟨ha, hb, r, hr, rfl, ho⟩ := repMap_value_iff.mp hv
    exact (functionValue_iff_graph rfl).mpr (hgraph ha hb hr ho)⟩
  exact hOld.trans (hu _ (binaryQuotientLift_factor hR hψ hcompat)).symm

private theorem intAddGraph_is_quotient_lift :
    functionTriple classPairs integersTA intAddGraph =
      binaryQuotientLift intDomain integersTA intRel (repMap intRepAdd) :=
  historical_operation_descends intRepAdd intAddGraph
    intRepAdd_exists_unique TA_PRO_00039_intRepAdd_well_defined intAddGraph_isFunc
    (fun {a b r} ha hb hr ho => mem_intAddGraph.mpr
      ⟨intClass_mem_integersTA ha, intClass_mem_integersTA hb, intClass_mem_integersTA hr,
        a, b, r, ha, hb, hr, rfl, rfl, rfl, ho⟩)

private theorem intMulGraph_is_quotient_lift :
    functionTriple classPairs integersTA intMulGraph =
      binaryQuotientLift intDomain integersTA intRel (repMap intRepMul) :=
  historical_operation_descends intRepMul intMulGraph
    intRepMul_exists_unique TA_PRO_00043_intRepMul_well_defined intMulGraph_isFunc
    (fun {a b r} ha hb hr ho => mem_intMulGraph.mpr
      ⟨intClass_mem_integersTA ha, intClass_mem_integersTA hb, intClass_mem_integersTA hr,
        a, b, r, ha, hb, hr, rfl, rfl, rfl, ho⟩)

#print axioms EquivalenceOn
#print axioms classOf
#print axioms classOf_eq_iff
#print axioms quotientSet
#print axioms mem_quotientSet_iff
#print axioms RespectsBinaryQuotient
#print axioms binaryQuotientRule
#print axioms binaryQuotientLift
#print axioms binaryQuotientLift_value_iff
#print axioms binaryQuotientLift_factor
#print axioms TA_THM_00023_binary_quotient
#print axioms historical_operation_descends
#print axioms intAddGraph_is_quotient_lift
#print axioms intMulGraph_is_quotient_lift
