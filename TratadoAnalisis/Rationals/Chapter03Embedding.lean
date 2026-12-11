import TratadoAnalisis.Integers.Chapter02Embedding
import TratadoAnalisis.Rationals.Archimedean

/-!
# Incrustaciones canónicas de los enteros y los naturales en los racionales

Los triples funcionales conservan los dominios, codominios y grafos de la
construcción conjuntista. La composición evalúa el grafo de los enteros y
luego el de los racionales mediante un testigo en el dominio intermedio.
-/

namespace TratadoAnalisis.Rationals.Chapter03Embedding

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.OrderDefinition
open TratadoAnalisis.Rationals.TotalOrder
open TratadoAnalisis.Rationals.OrderedFieldCompatibility
open TratadoAnalisis.Rationals.NatEmbedding
open TratadoAnalisis.Rationals.Archimedean
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionComposition
open TratadoAnalisis.Foundations.FunctionInverse

/-- §3.5.1. El grafo histórico con su dominio y codominio explícitos. -/
def ratEmbedTriple : ZFSet.{u} :=
  functionTriple integersTA rationalsTA ratEmbedGraph

theorem ratEmbedTriple_isFunction :
    IsFunctionTriple integersTA rationalsTA (ratEmbedTriple : ZFSet.{u}) :=
  TA_DEF_00018_functionTriple_iff.mpr ratEmbedGraph_isFunc

theorem ratEmbedTriple_value_iff_graph {a q : ZFSet.{u}} :
    FunctionValue integersTA rationalsTA ratEmbedTriple a q ↔
      ZFSet.pair a q ∈ ratEmbedGraph :=
  functionValue_iff_graph rfl

theorem ratEmbedTriple_value_iff {a q : ZFSet.{u}} :
    FunctionValue integersTA rationalsTA ratEmbedTriple a q ↔
      a ∈ integersTA ∧ q = ratClass (ZFSet.pair a intOne) := by
  rw [ratEmbedTriple_value_iff_graph]
  constructor
  · intro h
    exact (mem_ratEmbedGraph.mp h).2.2
  · rintro ⟨ha, rfl⟩
    exact ratEmbedGraph_value ha

/-- §3.5.2. Inyectividad del triple de §3.5.1. -/
theorem ratEmbedTriple_injective :
    InjectiveTriple integersTA rationalsTA (ratEmbedTriple : ZFSet.{u}) := by
  refine ⟨ratEmbedTriple_isFunction, ?_⟩
  intro a c q ha hc
  exact ratEmbedGraph_injective (ratEmbedTriple_value_iff_graph.mp ha)
    (ratEmbedTriple_value_iff_graph.mp hc)

theorem ratEmbedTriple_zero :
    FunctionValue integersTA rationalsTA ratEmbedTriple (intZero : ZFSet.{u}) ratZero :=
  ratEmbedTriple_value_iff_graph.mpr ratEmbedGraph_zero

theorem ratEmbedTriple_one :
    FunctionValue integersTA rationalsTA ratEmbedTriple (intOne : ZFSet.{u}) ratOne :=
  ratEmbedTriple_value_iff_graph.mpr ratEmbedGraph_one

theorem ratEmbedTriple_add {a c s x y z : ZFSet.{u}}
    (ha : FunctionValue integersTA rationalsTA ratEmbedTriple a x)
    (hc : FunctionValue integersTA rationalsTA ratEmbedTriple c y)
    (hs : FunctionValue integersTA rationalsTA ratEmbedTriple s z)
    (h : IntAdd a c s) : RatAdd x y z :=
  ratEmbedGraph_add (ratEmbedTriple_value_iff_graph.mp ha)
    (ratEmbedTriple_value_iff_graph.mp hc) (ratEmbedTriple_value_iff_graph.mp hs) h

theorem ratEmbedTriple_mul {a c p x y z : ZFSet.{u}}
    (ha : FunctionValue integersTA rationalsTA ratEmbedTriple a x)
    (hc : FunctionValue integersTA rationalsTA ratEmbedTriple c y)
    (hp : FunctionValue integersTA rationalsTA ratEmbedTriple p z)
    (h : IntMul a c p) : RatMul x y z :=
  ratEmbedGraph_mul (ratEmbedTriple_value_iff_graph.mp ha)
    (ratEmbedTriple_value_iff_graph.mp hc) (ratEmbedTriple_value_iff_graph.mp hp) h

theorem ratEmbedTriple_neg {a b x y : ZFSet.{u}}
    (ha : FunctionValue integersTA rationalsTA ratEmbedTriple a x)
    (hb : FunctionValue integersTA rationalsTA ratEmbedTriple b y)
    (h : IntNeg a b) : RatNeg x y :=
  ratEmbedGraph_neg (ratEmbedTriple_value_iff_graph.mp ha)
    (ratEmbedTriple_value_iff_graph.mp hb) h

/-- §3.7.9. Preservación y reflexión del orden por el mismo triple. -/
theorem ratEmbedTriple_le_iff {a c x y : ZFSet.{u}}
    (ha : FunctionValue integersTA rationalsTA ratEmbedTriple a x)
    (hc : FunctionValue integersTA rationalsTA ratEmbedTriple c y) :
    IntLE a c ↔ RatLE x y :=
  TA_PRO_00066_ratEmbed_order_iff (ratEmbedTriple_value_iff.mp ha).1
    (ratEmbedTriple_value_iff.mp hc).1 (ratEmbedTriple_value_iff_graph.mp ha)
    (ratEmbedTriple_value_iff_graph.mp hc)

theorem natRatEmbed_value_iff_graph {n q : ZFSet.{u}} :
    FunctionValue omegaTA rationalsTA natEmbeddingFunction n q ↔
      ZFSet.pair n q ∈ natEmbeddingGraph :=
  functionValue_iff_graph rfl

theorem natRatEmbed_value_iff {n q : ZFSet.{u}} :
    FunctionValue omegaTA rationalsTA natEmbeddingFunction n q ↔
      n ∈ omegaTA ∧ q = natRational n := by
  rw [natRatEmbed_value_iff_graph]
  constructor
  · intro h
    have hn := (TA_DEF_00063_mem_natEmbeddingGraph_iff.mp h).1
    exact ⟨hn, (natRational_value_iff hn).mp h⟩
  · rintro ⟨hn, rfl⟩
    exact natRational_graph hn

/-- §3.8.1. Igualdad de triples con la composición conjuntista de §0.6.4. -/
theorem natRatEmbed_eq_compose :
    (natEmbeddingFunction : ZFSet.{u}) =
      composeTriple omegaTA integersTA rationalsTA ratEmbedTriple intEmbedTriple := by
  have hcomp := composeTriple_isFunction intEmbedTriple_isFunction.{u}
    ratEmbedTriple_isFunction.{u}
  have hnu := TA_PRO_00014_mem_functionSpace_iff.mpr
    TA_DEF_00063_natEmbeddingFunction_isTriple.{u}
  have hcompM := TA_PRO_00014_mem_functionSpace_iff.mpr hcomp
  apply (function_eq_iff_values hnu hcompM).mpr
  intro n hn q r hq hr
  obtain ⟨z, _, hi, hj⟩ := (composeTriple_graph_iff
    (G := intEmbedGraph) (H := ratEmbedGraph) rfl rfl hn ratEmbedTriple_isFunction).mp hr
  have hrM := funcFoundational_value_mem ratEmbedGraph_isFunc hj
  have hrGraph := TA_DEF_00063_mem_natEmbeddingGraph_iff.mpr ⟨hn, hrM, z, hi, hj⟩
  exact funcFoundational_pair_value_unique TA_DEF_00063_natEmbeddingGraph_isFunc hn
    (natRatEmbed_value_iff_graph.mp hq) hrGraph

/-- §3.8.2. La inyectividad se enuncia para el objeto función canónico. -/
theorem natRatEmbed_injective :
    InjectiveTriple omegaTA rationalsTA (natEmbeddingFunction : ZFSet.{u}) := by
  refine ⟨TA_DEF_00063_natEmbeddingFunction_isTriple, ?_⟩
  intro m n q hm hn
  obtain ⟨hmM, hmQ⟩ := natRatEmbed_value_iff.mp hm
  obtain ⟨hnM, hnQ⟩ := natRatEmbed_value_iff.mp hn
  exact TA_COR_00008_natRational_injective hmM hnM (hmQ.symm.trans hnQ)

theorem natRatEmbed_zero :
    FunctionValue omegaTA rationalsTA natEmbeddingFunction (∅ : ZFSet.{u}) ratZero :=
  natRatEmbed_value_iff.mpr ⟨omegaTA_isInductive.1, TA_COR_00008_natRational_zero.symm⟩

theorem natRatEmbed_one :
    FunctionValue omegaTA rationalsTA natEmbeddingFunction (succ (∅ : ZFSet.{u})) ratOne :=
  natRatEmbed_value_iff.mpr ⟨omegaTA_isInductive.2 _ omegaTA_isInductive.1,
    TA_COR_00008_natRational_one.symm⟩

theorem natRatEmbed_add {m n s x y z : ZFSet.{u}}
    (hm : FunctionValue omegaTA rationalsTA natEmbeddingFunction m x)
    (hn : FunctionValue omegaTA rationalsTA natEmbeddingFunction n y)
    (hs : FunctionValue omegaTA rationalsTA natEmbeddingFunction s z)
    (h : ZFSet.pair (ZFSet.pair m n) s ∈ natAddGraph) : RatAdd x y z := by
  obtain ⟨hmM, rfl⟩ := natRatEmbed_value_iff.mp hm
  obtain ⟨hnM, rfl⟩ := natRatEmbed_value_iff.mp hn
  obtain ⟨_, rfl⟩ := natRatEmbed_value_iff.mp hs
  exact TA_COR_00008_natRational_add hmM hnM h

theorem natRatEmbed_mul {m n p x y z : ZFSet.{u}}
    (hm : FunctionValue omegaTA rationalsTA natEmbeddingFunction m x)
    (hn : FunctionValue omegaTA rationalsTA natEmbeddingFunction n y)
    (hp : FunctionValue omegaTA rationalsTA natEmbeddingFunction p z)
    (h : ZFSet.pair (ZFSet.pair m n) p ∈ natMulGraph) : RatMul x y z := by
  obtain ⟨hmM, rfl⟩ := natRatEmbed_value_iff.mp hm
  obtain ⟨hnM, rfl⟩ := natRatEmbed_value_iff.mp hn
  obtain ⟨_, rfl⟩ := natRatEmbed_value_iff.mp hp
  exact TA_COR_00008_natRational_mul hmM hnM h

theorem natRatEmbed_le_iff {m n x y : ZFSet.{u}}
    (hm : FunctionValue omegaTA rationalsTA natEmbeddingFunction m x)
    (hn : FunctionValue omegaTA rationalsTA natEmbeddingFunction n y) :
    NatLETA m n ↔ RatLE x y := by
  obtain ⟨hmM, rfl⟩ := natRatEmbed_value_iff.mp hm
  obtain ⟨hnM, rfl⟩ := natRatEmbed_value_iff.mp hn
  exact TA_COR_00008_natRational_order_iff hmM hnM

/-- §3.8.4. Propiedad arquimediana respecto de la incrustación natural canónica. -/
def RationalArchimedean : Prop :=
  ∀ q ∈ (rationalsTA : ZFSet.{u}), ∃ n ∈ (omegaTA : ZFSet.{u}),
    ∃ r : ZFSet.{u}, FunctionValue omegaTA rationalsTA natEmbeddingFunction n r ∧ RatLT q r

/-- §3.8.5. Cada racional está estrictamente por debajo de un valor de ν. -/
theorem rational_archimedean : RationalArchimedean.{u} := by
  intro q hq
  obtain ⟨n, hn, r, hnr, hlt⟩ := TA_THM_00031_rational_archimedean_graph hq
  exact ⟨n, hn, r, natRatEmbed_value_iff_graph.mpr hnr, hlt⟩

end TratadoAnalisis.Rationals.Chapter03Embedding
