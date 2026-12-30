import TratadoAnalisis.Chapter17.Continuity

/-! §§18.1 y 18.3. Los testigos finitos enumeran índices, no abiertos.
Se permite repetir índices sin cambiar el conjunto de puntos cubiertos. -/

namespace TratadoAnalisis.Chapter18

universe u v

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {K A B D : Set (El F)}

def imageSet (f : RFun D) : Set (El F) := {y | ∃ p : Point D, f p = y}

def Covers (K : Set (El F)) {I : Type v} (U : I → Set (El F)) :=
  ∀ x ∈ K, ∃ i, x ∈ U i

def Subcover (K : Set (El F)) {I : Type v} (U : I → Set (El F)) (l : List I) :=
  ∀ x ∈ K, ∃ i ∈ l, x ∈ U i

def Compact (K : Set (El F)) :=
  ∀ ⦃I : Type (u+1)⦄ (U : I → Set (El F)), (∀ i, OpenSet (U i)) →
    Covers K U → ∃ l, Subcover K U l

theorem compact_empty : Compact (∅ : Set (El F)) :=
  fun _ _ _ _ => ⟨[], fun _ h => False.elim h⟩

theorem compact_singleton (a : El F) : Compact ({a} : Set (El F)) := by
  intro I U _ hc
  obtain ⟨i, hi⟩ := hc a rfl
  refine ⟨[i], fun x hx => ⟨i, List.mem_cons_self, ?_⟩⟩
  exact (show x = a from hx).symm ▸ hi

theorem compact_union (h : Compact A) (k : Compact B) : Compact (A ∪ B) := by
  intro I U ho hc
  obtain ⟨l, hl⟩ := h U ho (fun x hx => hc x (Or.inl hx))
  obtain ⟨m, hm⟩ := k U ho (fun x hx => hc x (Or.inr hx))
  refine ⟨l ++ m, fun x hx => ?_⟩
  rcases hx with a | b
  · obtain ⟨i, hi, t⟩ := hl x a
    exact ⟨i, List.mem_append.mpr (Or.inl hi), t⟩
  · obtain ⟨i, hi, t⟩ := hm x b
    exact ⟨i, List.mem_append.mpr (Or.inr hi), t⟩

theorem compact_list_union {I : Type v} (U : I → Set (El F)) (h : ∀ i, Compact (U i))
    (l : List I) : Compact {x | ∃ i ∈ l, x ∈ U i} := by
  induction l with
  | nil =>
    have e : {x | ∃ i ∈ ([] : List I), x ∈ U i} = ∅ := by
      ext x
      simp
    rw [e]
    exact compact_empty
  | cons a l ih =>
    have e : {x | ∃ i ∈ a :: l, x ∈ U i} = U a ∪ {x | ∃ i ∈ l, x ∈ U i} := by
      ext x
      simp only [Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | hi, t⟩
        · exact Or.inl t
        · exact Or.inr ⟨i, hi, t⟩
      · rintro (t | ⟨i, hi, t⟩)
        · exact ⟨a, Or.inl rfl, t⟩
        · exact ⟨i, Or.inr hi, t⟩
    rw [e]
    exact compact_union (h a) ih

/-- §18.3.1. El mínimo se alcanza en un índice de la lista. -/
theorem finite_min {I : Type v} (r : I → Rad F) {l : List I} (h : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, (r i).val ≤ (r j).val := by
  induction l with
  | nil => exact (h rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨a, List.mem_cons_self, fun j hj => ?_⟩
      rw [List.mem_singleton.mp hj]
    | cons b l =>
      obtain ⟨i, hi, t⟩ := ih (List.cons_ne_nil _ _)
      rcases comparable (r a).val (r i).val with p | p
      · refine ⟨a, List.mem_cons_self, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | k
        · exact le_rfl
        · exact le_trans p (t j k)
      · refine ⟨i, List.mem_cons_of_mem _ hi, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | k
        · exact p
        · exact t j k

end

end TratadoAnalisis.Chapter18
