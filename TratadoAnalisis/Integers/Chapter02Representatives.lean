import TratadoAnalisis.Integers.Chapter02Embedding

/-!
# Representantes de las clases enteras

El criterio de igualdad y el criterio de orden se leen sobre los grafos de
los naturales conjuntistas. La forma normal se devuelve con un testigo
natural conjuntista y con la evaluación del triple de la incrustación.
-/

namespace TratadoAnalisis.Integers.Chapter02Representatives

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Domain
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Foundations.FunctionSpace

/-- §2.1.1: equivalencia sobre dos pares dados, sin cuantificar de nuevo sus coordenadas. -/
theorem intRel_pair_iff {a b c d : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA) (hd : d ∈ omegaTA) :
    intRel (ZFSet.pair a b) (ZFSet.pair c d) ↔
      ∃ s ∈ omegaTA, ZFSet.pair (ZFSet.pair a d) s ∈ natAddGraph ∧
        ZFSet.pair (ZFSet.pair b c) s ∈ natAddGraph := by
  constructor
  · rintro ⟨a', b', c', d', _, _, _, _, hp, hq, s, hs, hL, hR⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hq
    exact ⟨s, hs, hL, hR⟩
  · rintro ⟨s, hs, hL, hR⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, s, hs, hL, hR⟩

/-- §2.2.4: las clases son iguales si coinciden los valores de las dos sumas. -/
theorem intClass_eq_iff_cross_add {a b c d : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA) (hd : d ∈ omegaTA) :
    intClass (ZFSet.pair a b) = intClass (ZFSet.pair c d) ↔
      ∃ s ∈ omegaTA, ZFSet.pair (ZFSet.pair a d) s ∈ natAddGraph ∧
        ZFSet.pair (ZFSet.pair b c) s ∈ natAddGraph :=
  (TA_PRO_00038_intClass_eq_iff (mem_intDomain_iff.mpr ⟨a, b, ha, hb, rfl⟩)
    (mem_intDomain_iff.mpr ⟨c, d, hc, hd, rfl⟩)).trans (intRel_pair_iff ha hb hc hd)

/-- El natural conjuntista no nulo produce el entero por la incrustación. -/
def IntPositiveWitness (x n : ZFSet.{u}) : Prop :=
  n ∈ omegaTA ∧ n ≠ ∅ ∧ FunctionValue omegaTA integersTA intEmbedTriple n x

/-- El natural conjuntista no nulo produce el entero por incrustación y opuesto. -/
def IntNegativeWitness (x n : ZFSet.{u}) : Prop :=
  n ∈ omegaTA ∧ n ≠ ∅ ∧ ∃ e : ZFSet.{u},
    FunctionValue omegaTA integersTA intEmbedTriple n e ∧ IntNeg e x

private theorem ne_zero_encode_iff (n : Nat) :
    (natEncode n : ZFSet.{u}) ≠ ∅ ↔ n ≠ 0 :=
  ⟨fun h e => h (congrArg (fun k => (natEncode k : ZFSet.{u})) e),
    fun h e => h (natEncode_injective (show (natEncode n : ZFSet.{u}) = natEncode 0 from e))⟩

private theorem pos_code_iff {x : ZFSet.{u}} (n : Nat) :
    IntPositiveWitness x (natEncode n) ↔ n ≠ 0 ∧ x = intPositiveForm n := by
  constructor
  · rintro ⟨_, hn, hval⟩
    exact ⟨(ne_zero_encode_iff n).mp hn, (intEmbedTriple_value_iff.mp hval).2⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨natEncode_mem_omegaTA n, (ne_zero_encode_iff n).mpr hn,
      intEmbedTriple_value_iff_graph.mpr (intEmbedGraph_natEncode n)⟩

private theorem neg_code_iff {x : ZFSet.{u}} (n : Nat) :
    IntNegativeWitness x (natEncode n) ↔ n ≠ 0 ∧ x = intNegativeForm n := by
  constructor
  · rintro ⟨_, hn, e, hval, hneg⟩
    have he : e = intPositiveForm n := (intEmbedTriple_value_iff.mp hval).2
    rw [he] at hneg
    exact ⟨(ne_zero_encode_iff n).mp hn,
      IntNeg_unique (intPositiveForm_mem_integersTA n) hneg (intNeg_positive_negative n)⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨natEncode_mem_omegaTA n, (ne_zero_encode_iff n).mpr hn, intPositiveForm n,
      intEmbedTriple_value_iff_graph.mpr (intEmbedGraph_natEncode n), intNeg_positive_negative n⟩

/-- §2.8.1: las dos formas no nulas tienen un testigo único
    y las tres alternativas se excluyen mutuamente. -/
theorem int_sign_normal_form_graph {x : ZFSet.{u}} (hx : x ∈ integersTA) :
    (x = intZero ∨ (∃! n : ZFSet.{u}, IntPositiveWitness x n) ∨
      (∃! n : ZFSet.{u}, IntNegativeWitness x n)) ∧
    ¬ (x = intZero ∧ ∃ n : ZFSet.{u}, IntPositiveWitness x n) ∧
    ¬ (x = intZero ∧ ∃ n : ZFSet.{u}, IntNegativeWitness x n) ∧
    ¬ ((∃ n : ZFSet.{u}, IntPositiveWitness x n) ∧ ∃ n : ZFSet.{u}, IntNegativeWitness x n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases int_sign_normal_exists hx with h | ⟨n, hn, he⟩ | ⟨n, hn, he⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨natEncode n, (pos_code_iff n).mpr ⟨hn, he⟩, ?_⟩)
      intro m hm
      obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm.1
      exact congrArg natEncode (int_sign_normal_positive_unique ((pos_code_iff M).mp hm).2 he)
    · refine Or.inr (Or.inr ⟨natEncode n, (neg_code_iff n).mpr ⟨hn, he⟩, ?_⟩)
      intro m hm
      obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm.1
      exact congrArg natEncode (int_sign_normal_negative_unique ((neg_code_iff M).mp hm).2 he)
  · rintro ⟨h0, n, hn⟩
    obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn.1
    obtain ⟨hN, hForm⟩ := (pos_code_iff N).mp hn
    exact intPositiveForm_ne_zero hN (hForm.symm.trans h0)
  · rintro ⟨h0, n, hn⟩
    obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn.1
    obtain ⟨hN, hForm⟩ := (neg_code_iff N).mp hn
    exact intNegativeForm_ne_zero hN (hForm.symm.trans h0)
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm.1
    obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn.1
    obtain ⟨hM, hP⟩ := (pos_code_iff M).mp hm
    obtain ⟨hN, hNForm⟩ := (neg_code_iff N).mp hn
    exact intPositiveForm_ne_negativeForm hM hN (hP.symm.trans hNForm)

/-- §2.9.2: el criterio de orden compara las dos sumas
    en el portador conjuntista de naturales. -/
theorem intLE_class_iff_cross_add {a b c d s t : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA) (hd : d ∈ omegaTA)
    (hs : ZFSet.pair (ZFSet.pair a d) s ∈ natAddGraph)
    (ht : ZFSet.pair (ZFSet.pair c b) t ∈ natAddGraph) :
    IntLE (intClass (ZFSet.pair a b)) (intClass (ZFSet.pair c d)) ↔ NatLETA s t := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  obtain ⟨D, rfl⟩ := exists_natEncode_eq_of_mem hd
  rw [natAddGraph_natEncode_value_iff.mp hs, natAddGraph_natEncode_value_iff.mp ht]
  exact (TA_PRO_00048_intLE_natEncode_classes_iff A B C D).trans
    (NatLETA_natEncode_iff (A + D) (C + B)).symm

end TratadoAnalisis.Integers.Chapter02Representatives
