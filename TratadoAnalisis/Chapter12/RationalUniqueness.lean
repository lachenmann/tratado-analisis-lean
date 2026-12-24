import TratadoAnalisis.Chapter12.Embedding
import TratadoAnalisis.Rationals.Chapter03Operations
import TratadoAnalisis.Rationals.NatEmbedding

/-! §§12.2.8–12.3.2. Toda incrustación racional coincide, como triple,
con el descenso construido en §12.2.3. -/

namespace TratadoAnalisis.Chapter12

universe u

open Dedekind.FieldPredicates AbstractCompleteness.Manual0008
open AbstractCompleteness.Density0009 AbstractCompleteness.Chapter04Completion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.RelationalFunctions
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge
open Integers.Construction Integers.Operations Integers.Multiplication Integers.Algebra
open Integers.Order AbstractCompleteness.NumeralArithmetic
open Foundations.FunctionInverse Foundations.FunctionImage Foundations.FunctionComposition
open Rationals.IntegerPrep Rationals.Construction Rationals.Additive Rationals.Multiplicative
open Rationals.Algebra Rationals.OrderDefinition Rationals.Field

open Rationals.NatEmbedding Rationals.Chapter03Operations Integers.Domain
noncomputable section
variable {F : OrderedFieldData.{u}} {g : ZFSet.{u}}

private theorem embedding_natural (h : Emb QF F g) (n : Nat) :
    FunctionValue rationalsTA F.S g (natRational (natEncode n)) (num F n).val := by
  induction n with
  | zero =>
    rw [num_zero]
    exact h.2.2.2.1
  | succ n ih =>
    have hn := natRational_mem (natEncode_mem_omegaTA.{u} (n + 1))
    let v := readValue (F := F) h.2.2.1.1 hn
    have hv := read_spec (F := F) h.2.2.1.1 hn
    have e : num F n + 1 = v :=
      plus_eq (h.2.2.2.2.2.1 ih h.2.2.2.2.1 hv (natRational_add_nat n 1))
    change FunctionValue _ _ _ _ (num F (n + 1)).val
    rw [num_add, num_one, e]
    exact hv

private theorem embedding_integer (h : Emb QF F g) {x : ZFSet.{u}} (hx : x ∈ integersTA) :
    FunctionValue rationalsTA F.S g (ratClass (ZFSet.pair x intOne)) (integer F hx).val := by
  have hm := (mem_ratEmbedGraph.mp (ratEmbedGraph_value hx)).2.1
  obtain ⟨a, b, rfl⟩ := exists_natEncode_intClass_of_mem hx
  have hadd : IntAdd (intClass (ZFSet.pair (natEncode a) (natEncode b)) : ZFSet.{u})
      (intPositiveForm b) (intPositiveForm a) := by
    apply (intAddGraph_natEncode_classes_value_iff (A := a) (B := b) (C := b) (D := 0)).mpr
    exact (TA_PRO_00038_natEncode_class_eq_iff a 0 (a + b) (b + 0)).mpr (by omega)
  have hop := ratEmbedGraph_add (ratEmbedGraph_value hx)
    (ratEmbedGraph_value (intPositiveForm_mem_integersTA b))
    (ratEmbedGraph_value (intPositiveForm_mem_integersTA a)) hadd
  let v := readValue (F := F) h.2.2.1.1 hm
  have hv := read_spec (F := F) h.2.2.1.1 hm
  have e : v + num F b = num F a :=
    plus_eq (h.2.2.2.2.2.1 hv (embedding_natural h b) (embedding_natural h a) hop)
  have eq : integer F hx = v := by
    apply plus_cancel (z := num F b)
    rw [integer_code, minus_plus, e]
  rw [eq]
  exact hv

/-- La copia entera de §12.1 en ℚ da el grafo de inclusión del capítulo 3. -/
theorem integer_rational_graph {a : ZFSet.{u}} (ha : a ∈ integersTA) :
    ZFSet.pair a (integer QF ha).val ∈ ratEmbedGraph := by
  have hi : Emb QF QF (identityTriple rationalsTA) :=
    realize_embedding (fun x : Q => x) (identityTriple_isFunction rationalsTA)
      (fun x => identityTriple_value_iff.mpr ⟨x.mem, rfl⟩) rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
  rw [(identityTriple_value_iff.mp (embedding_integer hi ha)).2]
  exact ratEmbedGraph_value ha

theorem j_integer (E : OrderedFieldData.{u}) {a : ZFSet.{u}} (ha : a ∈ integersTA) :
    j E (integer QF ha) = integer E ha :=
  rational_integer E ha (integer QF ha).mem (integer_rational_graph ha)

theorem embedding_eq_canonical (h : Emb QF F g) : g = rationalCopy F := by
  apply rational_unique F h.2.2.1.1
  intro t
  obtain ⟨hb, i, hi, hm⟩ := ratDiv_embedded_ints t.hb
    (ratEmbedGraph_value t.ha) (ratEmbedGraph_value t.den)
  have him := (mem_ratNonzeroTA_iff.mp (funcFoundational_value_mem ratInvGraph_isFunc hi)).1
  let w := readValue (F := F) h.2.2.1.1 him
  have hw := read_spec (F := F) h.2.2.1.1 him
  have he : integer F t.den * w = 1 :=
    times_eq (h.2.2.2.2.2.2.1 (embedding_integer h t.den) hw h.2.2.2.2.1
      (TA_PRO_00063_inverse_law hb hi).1)
  have hq := ratClass_mem_rationalsTA t.domain
  let v := readValue (F := F) h.2.2.1.1 hq
  have hv := read_spec (F := F) h.2.2.1.1 hq
  have e : integer F t.ha * w = v :=
    times_eq (h.2.2.2.2.2.2.1 (embedding_integer h t.ha) hw hv hm)
  have eq : fraction F t = v := by
    apply times_cancel (denominator_ne F t.hb)
    rw [fraction_clear, ← e, times_swap, times_assoc, he, times_one]
  rw [eq]
  exact hv

theorem unique_rational_embedding (E : OrderedFieldData.{u}) : ∃! f, Emb QF E f :=
  ⟨rationalCopy E, rational_embedding E, fun _ h => embedding_eq_canonical h⟩

theorem completion_canonical (h : Completion F g) :
    g = rationalCopy F ∧ functionImage rationalsTA F.S g rationalsTA = prime F := by
  have e := embedding_eq_canonical (F := F) h.2
  exact ⟨e, e.symm ▸ rational_image_eq_prime F⟩

theorem canonical_completion (h : Complete F) : Completion F (rationalCopy F) :=
  ⟨h, rational_embedding F⟩

variable (em : ∀ p : Prop, p ∨ ¬p)

def Dense (E : OrderedFieldData.{u}) : Prop :=
  ∀ x y : El E, x < y → ∃ q : Q.{u}, x < j E q ∧ j E q < y

include em

theorem complete_arch (h : Complete F) : Arch F :=
  TA_THM_00037_archimedean_editorial_manual em _ _ _ _ _ _ h

theorem arch_image_dense (h : Arch F) :
    IsOrderDenseSubsetManual F.S (rationalImage F) F.ord := by
  rw [rational_image_eq_prime]
  exact TA_THM_00036_prime_dense_archimedean_manual em _ _ _ _ _ _ F.laws h

theorem arch_dense (h : Arch F) : Dense F := by
  intro x y lt
  obtain ⟨v, hv, hl, hr⟩ := (arch_image_dense em h).2 _ _ x.mem y.mem lt
  obtain ⟨_, q, hq, e⟩ := mem_functionImage_iff.mp hv
  have eq := functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (rational_isFunction F))
    hq e (rational_spec F hq)
  subst v
  exact ⟨⟨q, hq⟩, hl, hr⟩

theorem complete_dense (h : Complete F) : Dense F := arch_dense em (complete_arch em h)

end

end TratadoAnalisis.Chapter12
