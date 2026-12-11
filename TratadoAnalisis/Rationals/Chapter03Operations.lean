import TratadoAnalisis.Integers.Chapter02Embedding
import TratadoAnalisis.Rationals.Division
import TratadoAnalisis.Rationals.PositiveDenominator

/-! Las operaciones históricas son los únicos triples que satisfacen sus fórmulas de clase. -/

namespace TratadoAnalisis.Rationals.Chapter03Operations

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace
open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Integers.Construction
open TratadoAnalisis.Integers.Operations
open TratadoAnalisis.Integers.Multiplication
open TratadoAnalisis.Integers.Algebra
open TratadoAnalisis.Integers.Domain
open TratadoAnalisis.Integers.Chapter02Embedding
open TratadoAnalisis.Rationals.IntegerPrep
open TratadoAnalisis.Rationals.Construction
open TratadoAnalisis.Rationals.Additive
open TratadoAnalisis.Rationals.Multiplicative
open TratadoAnalisis.Rationals.Algebra
open TratadoAnalisis.Rationals.Field
open TratadoAnalisis.Rationals.Division
open TratadoAnalisis.Rationals.OrderPrep
open TratadoAnalisis.Rationals.PositiveDenominator

private theorem unique_triple_of_rule {A B G : ZFSet.{u}} (rule : ZFSet.{u} → ZFSet.{u} → Prop)
    (hG : IsFuncFoundational A B G)
    (htotal : ∀ x ∈ A, ∃ y, rule x y)
    (hgraph : ∀ x y, rule x y → ZFSet.pair x y ∈ G) :
    ∃! f : ZFSet.{u}, IsFunctionTriple A B f ∧
      ∀ x y, rule x y → FunctionValue A B f x y := by
  have hg : IsFunctionTriple A B (functionTriple A B G) := ⟨G, rfl, hG⟩
  have hgm := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  refine ⟨functionTriple A B G, ⟨hg, fun x y h => (functionValue_iff_graph rfl).mpr
    (hgraph x y h)⟩, ?_⟩
  rintro f ⟨hf, hrule⟩
  have hfm := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  apply (function_eq_iff_values hfm hgm).mpr
  intro x hx y z hy hz
  obtain ⟨w, hw⟩ := htotal x hx
  exact (functionValue_unique hfm hx hy (hrule x w hw)).trans
    (functionValue_unique hgm hx ((functionValue_iff_graph rfl).mpr (hgraph x w hw)) hz)

private theorem binary_triple_exists_unique
    (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) {G : ZFSet.{u}}
    (hG : IsFuncFoundational (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA G)
    (hrep : ∀ p ∈ ratDomain, ∀ q ∈ ratDomain, ∃! r, r ∈ ratDomain ∧ op p q r)
    (hgraph : ∀ p q r, p ∈ ratDomain → q ∈ ratDomain → r ∈ ratDomain → op p q r →
      ZFSet.pair (ZFSet.pair (ratClass p) (ratClass q)) (ratClass r) ∈ G) :
    ∃! f : ZFSet.{u},
      IsFunctionTriple (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f ∧
      ∀ p q r, p ∈ ratDomain → q ∈ ratDomain → r ∈ ratDomain → op p q r →
        FunctionValue (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f
          (ZFSet.pair (ratClass p) (ratClass q)) (ratClass r) := by
  let rule : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    ∃ p q r, p ∈ ratDomain ∧ q ∈ ratDomain ∧ r ∈ ratDomain ∧ op p q r ∧
      x = ZFSet.pair (ratClass p) (ratClass q) ∧ y = ratClass r
  have htotal : ∀ x ∈ cartesianProductFoundational rationalsTA rationalsTA, ∃ y, rule x y := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_cartesianProductFoundational_iff.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_rationalsTA_iff.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_rationalsTA_iff.mp hb
    obtain ⟨r, ⟨hr, ho⟩, _⟩ := hrep p hp q hq
    exact ⟨ratClass r, p, q, r, hp, hq, hr, ho, rfl, rfl⟩
  obtain ⟨f, ⟨hf, heval⟩, hu⟩ := unique_triple_of_rule rule hG htotal (by
    rintro _ _ ⟨p, q, r, hp, hq, hr, ho, rfl, rfl⟩
    exact hgraph p q r hp hq hr ho)
  refine ⟨f, ⟨hf, fun p q r hp hq hr ho => heval _ _ ⟨p, q, r, hp, hq, hr, ho, rfl, rfl⟩⟩, ?_⟩
  rintro g ⟨hg, hev⟩
  apply hu g
  refine ⟨hg, ?_⟩
  rintro _ _ ⟨p, q, r, hp, hq, hr, ho, rfl, rfl⟩
  exact hev p q r hp hq hr ho

/-- §3.3.3. La suma se caracteriza por su fórmula en todas las clases. -/
theorem ratAdd_triple_exists_unique :
    ∃! f : ZFSet.{u},
      IsFunctionTriple (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f ∧
      ∀ p q r, p ∈ ratDomain → q ∈ ratDomain → r ∈ ratDomain → ratRepAdd p q r →
        FunctionValue (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f
          (ZFSet.pair (ratClass p) (ratClass q)) (ratClass r) :=
  binary_triple_exists_unique ratRepAdd ratAddGraph_isFunc
    (fun _ hp _ hq => ratRepAdd_exists_unique hp hq)
    (fun _ _ _ hp hq hr ho => mem_ratAddGraph.mpr
      ⟨ratClass_mem_rationalsTA hp, ratClass_mem_rationalsTA hq, ratClass_mem_rationalsTA hr,
        _, _, _, hp, hq, hr, rfl, rfl, rfl, ho⟩)

/-- §3.3.7. El opuesto de la clase es la clase del opuesto del representante. -/
theorem ratNeg_triple_exists_unique :
    ∃! f : ZFSet.{u}, IsFunctionTriple rationalsTA rationalsTA f ∧
      ∀ a b na, a ∈ integersTA → b ∈ intNonzeroTA →
        IntNeg a na →
        FunctionValue rationalsTA rationalsTA f (ratClass (ZFSet.pair a b))
          (ratClass (ZFSet.pair na b)) := by
  let rule : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    ∃ a b na, a ∈ integersTA ∧ b ∈ intNonzeroTA ∧
      IntNeg a na ∧
      x = ratClass (ZFSet.pair a b) ∧ y = ratClass (ZFSet.pair na b)
  have htotal : ∀ x ∈ rationalsTA, ∃ y, rule x y := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_rationalsTA_iff.mp hx
    obtain ⟨r, ⟨_, a, b, na, ha, hb, rfl, rfl, hn⟩, _⟩ := ratRepNeg_exists_unique hp
    exact ⟨ratClass (ZFSet.pair na b), a, b, na, ha, hb, hn, rfl, rfl⟩
  obtain ⟨f, ⟨hf, heval⟩, hu⟩ := unique_triple_of_rule rule ratNegGraph_isFunc htotal (by
    rintro _ _ ⟨a, b, na, ha, hb, hn, rfl, rfl⟩
    exact ratNegGraph_classes ha hb hn)
  refine ⟨f, ⟨hf, fun a b na ha hb hn => heval _ _ ⟨a, b, na, ha, hb, hn, rfl, rfl⟩⟩, ?_⟩
  rintro g ⟨hg, hev⟩
  apply hu g
  refine ⟨hg, ?_⟩
  rintro _ _ ⟨a, b, na, ha, hb, hn, rfl, rfl⟩
  exact hev a b na ha hb hn

/-- §3.4.3. El producto se caracteriza por su fórmula en todas las clases. -/
theorem ratMul_triple_exists_unique :
    ∃! f : ZFSet.{u},
      IsFunctionTriple (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f ∧
      ∀ p q r, p ∈ ratDomain → q ∈ ratDomain → r ∈ ratDomain → ratRepMul p q r →
        FunctionValue (cartesianProductFoundational rationalsTA rationalsTA) rationalsTA f
          (ZFSet.pair (ratClass p) (ratClass q)) (ratClass r) :=
  binary_triple_exists_unique ratRepMul ratMulGraph_isFunc
    (fun _ hp _ hq => ratRepMul_exists_unique hp hq)
    (fun _ _ _ hp hq hr ho => mem_ratMulGraph.mpr
      ⟨ratClass_mem_rationalsTA hp, ratClass_mem_rationalsTA hq, ratClass_mem_rationalsTA hr,
        _, _, _, hp, hq, hr, rfl, rfl, rfl, ho⟩)

/-- §3.6.3. Unicidad de la función recíproca entre todos los triples de no nulos. -/
theorem ratInv_triple_exists_unique :
    ∃! f : ZFSet.{u}, IsFunctionTriple ratNonzeroTA ratNonzeroTA f ∧
      ∀ a b, a ∈ intNonzeroTA → b ∈ intNonzeroTA →
        FunctionValue ratNonzeroTA ratNonzeroTA f (ratClass (ZFSet.pair a b))
          (ratClass (ZFSet.pair b a)) := by
  let rule : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    ∃ a b, a ∈ intNonzeroTA ∧ b ∈ intNonzeroTA ∧
      x = ratClass (ZFSet.pair a b) ∧ y = ratClass (ZFSet.pair b a)
  have htotal : ∀ x ∈ ratNonzeroTA, ∃ y, rule x y := by
    intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_nonzero_ratClass_pair_of_mem hx
    exact ⟨ratClass (ZFSet.pair b a), a, b, ha, hb, rfl, rfl⟩
  obtain ⟨f, ⟨hf, heval⟩, hu⟩ := unique_triple_of_rule rule ratInvGraph_isFunc htotal (by
    rintro _ _ ⟨a, b, ha, hb, rfl, rfl⟩
    exact ratInvGraph_classes ha hb)
  refine ⟨f, ⟨hf, fun a b ha hb => heval _ _ ⟨a, b, ha, hb, rfl, rfl⟩⟩, ?_⟩
  rintro g ⟨hg, hev⟩
  apply hu g
  refine ⟨hg, ?_⟩
  rintro _ _ ⟨a, b, ha, hb, rfl, rfl⟩
  exact hev a b ha hb

/-- §3.6.6. Dividir las imágenes de dos enteros da la clase de su par. -/
theorem ratDiv_embedded_ints {a b x y : ZFSet.{u}} (hb : b ∈ intNonzeroTA)
    (hx : ZFSet.pair a x ∈ ratEmbedGraph) (hy : ZFSet.pair b y ∈ ratEmbedGraph) :
    y ∈ ratNonzeroTA ∧ RatDiv x y (ratClass (ZFSet.pair a b)) := by
  obtain ⟨ha, _, _, rfl⟩ := mem_ratEmbedGraph.mp hx
  obtain ⟨_, _, _, rfl⟩ := mem_ratEmbedGraph.mp hy
  have hbInt := (mem_intNonzeroTA_iff.mp hb).1
  have hOne : (intOne : ZFSet.{u}) ∈ integersTA := intOne_mem_integersTA
  obtain ⟨a', _, haa⟩ := intMul_exists ha hOne
  obtain ⟨b', _, hbb⟩ := intMul_exists hOne hbInt
  have ha' := intMul_one_right ha haa
  have hb' := intMul_one_left hbInt hbb
  subst a'
  subst b'
  exact ⟨ratClass_swapped_mem_ratNonzeroTA intOne_mem_intNonzeroTA hb,
    ratClass (ZFSet.pair intOne b), ratInvGraph_classes hb intOne_mem_intNonzeroTA,
    ratMulGraph_classes ha intOne_mem_intNonzeroTA hOne hb haa hbb⟩

/-- §3.7.1. El denominador positivo es la imagen de un natural conjuntista no nulo. -/
theorem rat_positive_denominator {q : ZFSet.{u}} (hq : q ∈ rationalsTA) :
    ∃ a ∈ integersTA, ∃ n ∈ omegaTA, n ≠ ∅ ∧ ∃ b : ZFSet.{u},
      FunctionValue omegaTA integersTA intEmbedTriple n b ∧
      IntLT intZero b ∧ q = ratClass (ZFSet.pair a b) := by
  obtain ⟨a, n, ha, hn, hpos, hq'⟩ := TA_LEM_00013_positive_denominator hq
  refine ⟨a, ha, natEncode n, natEncode_mem_omegaTA n, ?_, intPositiveForm n, ?_, hpos, hq'⟩
  · intro h
    exact hn (natEncode_injective (show (natEncode n : ZFSet.{u}) = natEncode 0 from h))
  · exact intEmbedTriple_value_iff_graph.mpr (intEmbedGraph_natEncode n)

end TratadoAnalisis.Rationals.Chapter03Operations
