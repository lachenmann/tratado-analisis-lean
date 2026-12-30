import TratadoAnalisis.Chapter18.Core

/-! §§18.1.1–2. La lista es un testigo auxiliar. La finitud se define por una
biyección de un ordinal natural, incluido el ordinal vacío. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {K A B D : Set (El F)}

open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.FunctionInverse
open Foundations.RelationalFunctions Naturals.Foundational Naturals.ArithmeticBridge

variable {S T : ZFSet.{u}}

def FiniteSet (S : ZFSet.{u}) := ∃ (n : Nat) (g : ZFSet.{u}), BijectiveTriple (natEncode n) S g

def Listed (S : ZFSet.{u}) := ∃ l : List ZFSet.{u}, ∀ x, x ∈ S ↔ x ∈ l

theorem finite_empty : FiniteSet (∅ : ZFSet.{u}) := by
  let g := functionOfRelation (∅ : ZFSet.{u}) ∅ (fun _ _ => False)
  have hg : IsFunctionTriple ∅ ∅ g :=
    TA_PRO_00014_mem_functionSpace_iff.mp (functionOfRelation_mem fun x hx =>
      (ZFSet.notMem_empty x hx).elim)
  refine ⟨0, g, ⟨hg, ?_⟩, hg, fun x hx => (ZFSet.notMem_empty x hx).elim⟩
  intro i j y h
  exact (functionOfRelation_value_iff.mp h).2.2.elim

theorem FiniteSet.adjoin (em : ∀ p : Prop, p ∨ ¬p) (h : FiniteSet S) (z : ZFSet.{u}) :
    FiniteSet (insert z S) := by
  rcases em (z ∈ S) with hz | hz
  · have e : insert z S = S := ZFSet.ext fun _ => ZFSet.mem_insert_iff.trans
      ⟨fun t => t.elim (fun k => k.symm ▸ hz) id, Or.inr⟩
    rw [e]
    exact h
  obtain ⟨n, g, ⟨hg, inj⟩, _, onto⟩ := h
  let N := natEncode.{u} n
  let R := fun i y => (i = N ∧ y = z) ∨ (i ∈ N ∧ FunctionValue N S g i y)
  have old := TA_PRO_00014_mem_functionSpace_iff.mpr hg
  have neq : N ∉ N := fun t =>
    Nat.lt_irrefl n ((Naturals.OrderedArithmetic.natEncode_mem_natEncode_iff n n).mp t)
  have total : ∀ i ∈ insert N N, ∃! y, y ∈ insert z S ∧ R i y := by
    intro i hi
    rcases ZFSet.mem_insert_iff.mp hi with rfl | k
    · refine ⟨z, ⟨ZFSet.mem_insert_iff.mpr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨_, ⟨_, rfl⟩ | a⟩
      · rfl
      · exact (neq a.1).elim
    obtain ⟨y, ⟨hy, t⟩, _⟩ := functionValue_exists_unique old k
    refine ⟨y, ⟨ZFSet.mem_insert_iff.mpr (Or.inr hy), Or.inr ⟨k, t⟩⟩, ?_⟩
    rintro w ⟨_, ⟨e, _⟩ | a⟩
    · exact (neq (e ▸ k)).elim
    · exact functionValue_unique old k a.2 t
  let f := functionOfRelation (insert N N) (insert z S) R
  have hf : IsFunctionTriple (insert N N) (insert z S) f :=
    TA_PRO_00014_mem_functionSpace_iff.mp (functionOfRelation_mem total)
  refine ⟨n+1, f, ⟨hf, ?_⟩, hf, ?_⟩
  · intro i j y hi hj
    rcases (functionOfRelation_value_iff.mp hi).2.2 with ⟨a, b⟩ | a <;>
      rcases (functionOfRelation_value_iff.mp hj).2.2 with ⟨c, d⟩ | c
    · exact a.trans c.symm
    · exact (hz (b ▸ functionValue_mem old c.2)).elim
    · exact (hz (d ▸ functionValue_mem old a.2)).elim
    · exact inj a.2 c.2
  · intro y hy
    rcases ZFSet.mem_insert_iff.mp hy with rfl | t
    · have k : N ∈ insert N N := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
      exact ⟨N, k, functionOfRelation_value_iff.mpr ⟨k, hy, Or.inl ⟨rfl, rfl⟩⟩⟩
    obtain ⟨i, hi, a⟩ := onto y t
    have k := ZFSet.mem_insert_iff.mpr (Or.inr hi : i = N ∨ i ∈ N)
    exact ⟨i, k, functionOfRelation_value_iff.mpr ⟨k, hy, Or.inr ⟨hi, a⟩⟩⟩

private theorem ordinalList (n : Nat) :
    ∃ l : List ZFSet.{u}, ∀ x, x ∈ natEncode n ↔ x ∈ l := by
  induction n with
  | zero => exact ⟨[], fun x => ⟨fun h => (ZFSet.notMem_empty x h).elim,
      fun h => (List.not_mem_nil h).elim⟩⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨natEncode n :: l, fun x => ?_⟩
    change x ∈ insert (natEncode n) (natEncode n) ↔ _
    rw [ZFSet.mem_insert_iff, List.mem_cons, hl]

theorem FiniteSet.listed (h : FiniteSet S) : Listed S := by
  obtain ⟨n, g, _, hg, onto⟩ := h
  let e (i : ZFSet.{u}) := uniqueOutput S (FunctionValue (natEncode n) S g i)
  have spec (i) (hi : i ∈ natEncode n) : e i ∈ S ∧ FunctionValue (natEncode n) S g i (e i) :=
    output_spec (functionValue_exists_unique (TA_PRO_00014_mem_functionSpace_iff.mpr hg) hi)
  obtain ⟨l, hl⟩ := ordinalList.{u} n
  refine ⟨l.map e, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨i, hi, t⟩ := onto y hy
    exact List.mem_map.mpr ⟨i, (hl i).mp hi, functionValue_unique
      (TA_PRO_00014_mem_functionSpace_iff.mpr hg) hi (spec i hi).2 t⟩
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact (spec i ((hl i).mpr hi)).1

/-- Sólo se insertan los elementos de la lista que pertenecen al subconjunto. -/
theorem finite_of_list (em : ∀ p : Prop, p ∨ ¬p) (l : List ZFSet.{u})
    (h : ∀ x ∈ S, x ∈ l) : FiniteSet S := by
  induction l generalizing S with
  | nil =>
    have e : S = ∅ := ZFSet.ext fun x => ⟨fun k => (List.not_mem_nil (h x k)).elim,
      fun k => (ZFSet.notMem_empty x k).elim⟩
    rw [e]
    exact finite_empty
  | cons z l ih =>
    rcases em (z ∈ S) with hz | hz
    · let T := ZFSet.sep (fun x => x ≠ z) S
      have sub : ∀ x ∈ T, x ∈ l := fun x hx =>
        (List.mem_cons.mp (h x (ZFSet.mem_sep.mp hx).1)).resolve_left (ZFSet.mem_sep.mp hx).2
      have e : S = insert z T := by
        apply ZFSet.ext
        intro x
        rw [ZFSet.mem_insert_iff]
        constructor
        · intro hx
          exact (em (x = z)).imp id fun k => ZFSet.mem_sep.mpr ⟨hx, k⟩
        · rintro (rfl | k)
          · exact hz
          · exact (ZFSet.mem_sep.mp k).1
      rw [e]
      exact (ih sub).adjoin em z
    exact ih fun x hx => (List.mem_cons.mp (h x hx)).resolve_left fun k => hz (k ▸ hx)

theorem finite_iff_listed (em : ∀ p : Prop, p ∨ ¬p) : FiniteSet S ↔ Listed S :=
  ⟨FiniteSet.listed, fun ⟨l, hl⟩ => finite_of_list em l fun x => (hl x).mp⟩

theorem FiniteSet.subset (em : ∀ p : Prop, p ∨ ¬p) (h : FiniteSet S) (k : T ⊆ S) :
    FiniteSet T := by
  obtain ⟨l, hl⟩ := h.listed
  exact finite_of_list em l fun x hx => (hl x).mp (k hx)

theorem FiniteSet.union (em : ∀ p : Prop, p ∨ ¬p) (h : FiniteSet S) (k : FiniteSet T) :
    FiniteSet (S ∪ T) := by
  obtain ⟨l, hl⟩ := h.listed
  obtain ⟨m, hm⟩ := k.listed
  exact finite_of_list em (l ++ m) fun x hx =>
    List.mem_append.mpr ((ZFSet.mem_union.mp hx).imp (hl x).mp (hm x).mp)

end

end TratadoAnalisis.Chapter18
