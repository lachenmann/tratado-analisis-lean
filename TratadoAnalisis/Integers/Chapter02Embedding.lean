import TratadoAnalisis.Integers.Order
import TratadoAnalisis.Foundations.FunctionInverse

/-!
# La incrustación canónica como triple funcional

El triple usa el grafo histórico sin modificarlo. En las leyes de preservación
los argumentos, sus imágenes y los resultados son elementos de los conjuntos
del tratado. Los códigos solo se usan localmente dentro de las pruebas.
-/

namespace TratadoAnalisis.Integers.Chapter02Embedding

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Foundations.FunctionInverse

/-- §2.7.1: el grafo canónico con su dominio y codominio explícitos. -/
def intEmbedTriple : ZFSet.{u} :=
  functionTriple omegaTA integersTA intEmbedGraph

theorem intEmbedTriple_isFunction :
    IsFunctionTriple omegaTA integersTA (intEmbedTriple : ZFSet.{u}) :=
  ⟨intEmbedGraph, rfl, intEmbedGraph_isFunc⟩

theorem intEmbedTriple_value_iff_graph {n z : ZFSet.{u}} :
    FunctionValue omegaTA integersTA intEmbedTriple n z ↔
      ZFSet.pair n z ∈ intEmbedGraph :=
  functionValue_iff_graph rfl

theorem intEmbedTriple_value_iff {n z : ZFSet.{u}} :
    FunctionValue omegaTA integersTA intEmbedTriple n z ↔
      n ∈ omegaTA ∧ z = intClass (ZFSet.pair n (∅ : ZFSet.{u})) := by
  rw [intEmbedTriple_value_iff_graph, mem_intEmbedGraph]
  constructor
  · intro h
    exact h.2.2
  · rintro ⟨hn, rfl⟩
    have hrep : ZFSet.pair n (∅ : ZFSet.{u}) ∈ intDomain :=
      mem_intDomain_iff.mpr ⟨n, ∅, hn, omegaTA_isInductive.1, rfl⟩
    exact ⟨hn, intClass_mem_integersTA hrep, hn, rfl⟩

theorem intEmbedTriple_injective :
    InjectiveTriple omegaTA integersTA (intEmbedTriple : ZFSet.{u}) := by
  refine ⟨intEmbedTriple_isFunction, ?_⟩
  intro a b z ha hb
  exact intEmbedGraph_injective (intEmbedTriple_value_iff.mp ha).1
    (intEmbedTriple_value_iff.mp hb).1 (intEmbedTriple_value_iff_graph.mp ha)
    (intEmbedTriple_value_iff_graph.mp hb) rfl

theorem intEmbedTriple_zero :
    FunctionValue omegaTA integersTA intEmbedTriple (∅ : ZFSet.{u}) intZero :=
  intEmbedTriple_value_iff_graph.mpr intEmbedGraph_zero

theorem intEmbedTriple_one :
    FunctionValue omegaTA integersTA intEmbedTriple (succ (∅ : ZFSet.{u})) intOne :=
  intEmbedTriple_value_iff_graph.mpr intEmbedGraph_one

/-- §2.7.2: el diagrama de la suma conmuta para todos los valores de los grafos. -/
theorem intEmbedTriple_add {a b c x y z : ZFSet.{u}}
    (ha : FunctionValue omegaTA integersTA intEmbedTriple a x)
    (hb : FunctionValue omegaTA integersTA intEmbedTriple b y)
    (hc : FunctionValue omegaTA integersTA intEmbedTriple c z)
    (h : ZFSet.pair (ZFSet.pair a b) c ∈ natAddGraph) :
    IntAdd x y z := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem (intEmbedTriple_value_iff.mp ha).1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem (intEmbedTriple_value_iff.mp hb).1
  have he := natAddGraph_natEncode_value_iff.mp h
  subst c
  rw [(intEmbedTriple_value_iff.mp ha).2, (intEmbedTriple_value_iff.mp hb).2,
    (intEmbedTriple_value_iff.mp hc).2]
  exact (intEmbedGraph_add_nat.{u,u,u,u} A B).2.2.2

/-- §2.7.2: el diagrama del producto conmuta para todos los valores de los grafos. -/
theorem intEmbedTriple_mul {a b c x y z : ZFSet.{u}}
    (ha : FunctionValue omegaTA integersTA intEmbedTriple a x)
    (hb : FunctionValue omegaTA integersTA intEmbedTriple b y)
    (hc : FunctionValue omegaTA integersTA intEmbedTriple c z)
    (h : ZFSet.pair (ZFSet.pair a b) c ∈ natMulGraph) :
    IntMul x y z := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem (intEmbedTriple_value_iff.mp ha).1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem (intEmbedTriple_value_iff.mp hb).1
  have he := natMulGraph_natEncode_value_iff.mp h
  subst c
  rw [(intEmbedTriple_value_iff.mp ha).2, (intEmbedTriple_value_iff.mp hb).2,
    (intEmbedTriple_value_iff.mp hc).2]
  exact (intEmbedGraph_mul_nat.{u,u,u,u} A B).2.2.2

/-- §2.9.5: preservación y reflexión del orden por el mismo triple. -/
theorem intEmbedTriple_le_iff {a b x y : ZFSet.{u}}
    (ha : FunctionValue omegaTA integersTA intEmbedTriple a x)
    (hb : FunctionValue omegaTA integersTA intEmbedTriple b y) :
    NatLETA a b ↔ IntLE x y :=
  TA_PRO_00050_embedding_order_iff (intEmbedTriple_value_iff.mp ha).1
    (intEmbedTriple_value_iff.mp hb).1 (intEmbedTriple_value_iff_graph.mp ha)
    (intEmbedTriple_value_iff_graph.mp hb)

end TratadoAnalisis.Integers.Chapter02Embedding
