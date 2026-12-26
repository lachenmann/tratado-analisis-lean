import TratadoAnalisis.Chapter17.Polynomials

/-! §17.5.1. Dominio finito de los coeficientes, sucesión de términos y grafo de la suma. -/

namespace TratadoAnalisis.Chapter17

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Foundations.FunctionTriple Foundations.FunctionSpace
open Naturals.Foundational Naturals.Recursion Naturals.ArithmeticBridge

variable {m : Nat} {g : ZFSet.{u}}

def coeffDomain (m : Nat) : ZFSet.{u} := indices (fun k => k ≤ m)

theorem mem_coeff {k : Nat} : natEncode.{u} k ∈ coeffDomain m ↔ k ≤ m :=
  mem_indices _ _

def coeffGraph (c : Coeffs F m) : ZFSet.{u} :=
  descend (coeffDomain m) (fun k : {i : Nat // i ≤ m} => natEncode k.val)
    (fun k => c k.val k.property)

theorem coeff_function (c : Coeffs F m) : IsFunctionTriple (coeffDomain m) F.S (coeffGraph c) := by
  apply descend_isFunction
  · intro i hi
    unfold coeffDomain indices at hi
    obtain ⟨k, rfl, hk⟩ := (ZFSet.mem_sep.mp hi).2
    exact ⟨⟨k, hk⟩, rfl⟩
  · intro i j e
    have h : i = j := Subtype.ext (natEncode_injective e)
    rw [h]

theorem coeff_value (c : Coeffs F m) (k : Nat) (h : k ≤ m) :
    FunctionValue (coeffDomain m) F.S (coeffGraph c) (natEncode k) (c k h).val :=
  descend_value (p := fun i : {j : Nat // j ≤ m} => natEncode i.val)
    (f := fun i => c i.val i.property) ⟨k, h⟩ (mem_coeff.mpr h)

def readCoeffs (hg : IsFunctionTriple (coeffDomain m) F.S g) : Coeffs F m :=
  fun _ h => readValue hg (mem_coeff.mpr h)

theorem coeff_read (c : Coeffs F m) : readCoeffs (coeff_function c) = c := by
  funext k h
  exact read_eq _ _ (coeff_value c k h)

theorem read_coeff_graph (hg : IsFunctionTriple (coeffDomain m) F.S g) :
    coeffGraph (readCoeffs hg) = g :=
  (descend_unique (coeff_function (readCoeffs hg)) hg
    (fun k => read_spec (F := F) hg (mem_coeff.mpr k.property))).symm

theorem terms_graph (c : Coeffs F m) (x : El F) :
    IsFunctionTriple omegaTA F.S (graph (polyTerms c x)) ∧
    (∀ k, ∀ h : k ≤ m, FunctionValue omegaTA F.S (graph (polyTerms c x))
      (natEncode k) (c k h * powers x k).val) ∧
    (∀ k, m < k → FunctionValue omegaTA F.S (graph (polyTerms c x))
      (natEncode k) (0 : El F).val) := by
  refine ⟨graph_function _, fun k h => ?_, fun k h => ?_⟩
  · rw [← poly_term c x h]
    exact term _ _
  · rw [← poly_tail c x h]
    exact term _ _

theorem polynomial_graph (c : Coeffs F m) :
    ∃! t, IsFunctionTriple (encode (Set.univ : Set (El F))) F.S t ∧
      ∀ x : El F, FunctionValue (encode (Set.univ : Set (El F))) F.S t
        x.val (sums (polyTerms c x) m).val := by
  obtain ⟨t, ⟨ht, v⟩, u⟩ := funTriple_unique (polynomial c)
  exact ⟨t, ⟨ht, fun x => v ⟨x, trivial⟩⟩, fun _ h => u _ ⟨h.1, fun x => h.2 x.val⟩⟩

theorem polynomial_from_triple (hg : IsFunctionTriple (coeffDomain m) F.S g) :
    coeffGraph (readCoeffs hg) = g ∧ Cont (polynomial (readCoeffs hg)) ∧
      ∃! t, Represents (polynomial (readCoeffs hg)) t :=
  ⟨read_coeff_graph hg, continuous_polynomial _, funTriple_unique _⟩

end

end TratadoAnalisis.Chapter17
