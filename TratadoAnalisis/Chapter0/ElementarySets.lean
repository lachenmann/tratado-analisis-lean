import Mathlib.SetTheory.ZFC.Basic

/-!
# Conjuntos elementales y producto cartesiano

Cotejo de §§0.2–3 en el portador conjuntista. Los controles históricos
sobre `Set α` se conservan. No se formaliza aquí una nueva teoría ZF:
se reutiliza la infraestructura `ZFSet`.
-/

namespace TratadoAnalisis.Chapter0.ElementarySets

universe u

theorem TA_PRO_00001_subset_refl (A : ZFSet.{u}) : A ⊆ A :=
  fun _ h => h

theorem TA_PRO_00002_subset_trans {A B C : ZFSet.{u}} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    A ⊆ C :=
  fun _ h => hBC (hAB h)

theorem TA_THM_00001_subset_antisymm {A B : ZFSet.{u}} :
    A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · rintro rfl
    exact ⟨TA_PRO_00001_subset_refl A, TA_PRO_00001_subset_refl A⟩
  · rintro ⟨hAB, hBA⟩
    apply ZFSet.ext
    intro x
    exact ⟨fun h => hAB h, fun h => hBA h⟩

/-- §0.2.5: se separa el predicado imposible dentro de un ambiente. -/
theorem empty_exists_unique_from (A : ZFSet.{u}) :
    ∃! E : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∉ E := by
  have hE : ∀ x : ZFSet.{u}, x ∉ A.sep (fun y => y ≠ y) := by
    intro x hx
    exact (ZFSet.mem_sep.mp hx).2 rfl
  refine ⟨A.sep (fun x => x ≠ x), hE, ?_⟩
  intro F hF
  apply ZFSet.ext
  intro x
  exact ⟨fun hx => (hF x hx).elim, fun hx => (hE x hx).elim⟩

theorem TA_PRO_00003_empty_exists_unique :
    ∃! E : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∉ E :=
  empty_exists_unique_from ZFSet.omega

theorem TA_PRO_00004_empty_subset (A : ZFSet.{u}) : (∅ : ZFSet.{u}) ⊆ A :=
  fun x hx => (ZFSet.notMem_empty x hx).elim

/-- §§0.2.9–13: las operaciones del tratado se leen por pertenencia. -/
theorem binary_membership_laws (A B x : ZFSet.{u}) :
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧
    (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ A \ B ↔ x ∈ A ∧ x ∉ B) :=
  ⟨ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff⟩

theorem mem_powerset_iff {A X : ZFSet.{u}} : X ∈ ZFSet.powerset A ↔ X ⊆ A :=
  ZFSet.mem_powerset

/-- §0.2.14. -/
def DisjointSets (A B : ZFSet.{u}) : Prop := A ∩ B = ∅

theorem singleton_eq_iff {a b : ZFSet.{u}} : ({a} : ZFSet.{u}) = {b} ↔ a = b := by
  constructor
  · intro h
    have ha : a ∈ ({a} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    exact ZFSet.mem_singleton.mp (h ▸ ha)
  · rintro rfl
    rfl

/-- §0.3.3: el par no ordenado admite las dos correspondencias. -/
theorem unordered_pair_eq_iff {a b c d : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({a, b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inl rfl)
    have hb : b ∈ ({a, b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    have hc : c ∈ ({c, d} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inl rfl)
    have hd : d ∈ ({c, d} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    rcases ZFSet.mem_pair.mp (h ▸ ha) with hac | had
    · rcases ZFSet.mem_pair.mp (h ▸ hb) with hbc | hbd
      · have hda : d = a := (ZFSet.mem_pair.mp (h.symm ▸ hd)).elim id
            (fun hdb => hdb.trans (hbc.trans hac.symm))
        exact Or.inl ⟨hac, (hbc.trans hac.symm).trans hda.symm⟩
      · exact Or.inl ⟨hac, hbd⟩
    · rcases ZFSet.mem_pair.mp (h ▸ hb) with hbc | hbd
      · exact Or.inr ⟨had, hbc⟩
      · have hca : c = a := (ZFSet.mem_pair.mp (h.symm ▸ hc)).elim id
            (fun hcb => hcb.trans (hbd.trans had.symm))
        exact Or.inr ⟨had, (hbd.trans had.symm).trans hca.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply ZFSet.ext
      intro x
      exact ZFSet.mem_pair.trans (or_comm.trans ZFSet.mem_pair.symm)

/-- §§0.3.1 y 0.3.4: el par de Kuratowski de la infraestructura es el del texto. -/
theorem ordered_pair_formula (a b : ZFSet.{u}) :
    ZFSet.pair a b = ({{a}, {a, b}} : ZFSet.{u}) := rfl

theorem ordered_pair_eq_iff {a b c d : ZFSet.{u}} :
    ZFSet.pair a b = ZFSet.pair c d ↔ a = c ∧ b = d :=
  ⟨(fun h => ZFSet.pair_injective h), fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

/-- §§0.3.6–7: el producto existente es el conjunto determinado por la fórmula. -/
theorem cartesian_product_exists_unique (A B : ZFSet.{u}) :
    ∃! X : ZFSet.{u}, ∀ p : ZFSet.{u},
      p ∈ X ↔ ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b := by
  have hProd (p : ZFSet.{u}) :
      p ∈ ZFSet.prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b := by
    rw [ZFSet.prod, ZFSet.pairSep, ZFSet.mem_sep]
    constructor
    · rintro ⟨_, a, ha, b, hb, hp, _⟩
      exact ⟨a, ha, b, hb, hp⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨?_, a, ha, b, hb, rfl, True.intro⟩
      apply ZFSet.mem_powerset.mpr
      intro U hU
      rw [ZFSet.pair] at hU
      rcases ZFSet.mem_pair.mp hU with rfl | rfl
      · apply ZFSet.mem_powerset.mpr
        intro x hx
        have he : x = a := ZFSet.mem_singleton.mp hx
        subst x
        exact ZFSet.mem_union.mpr (Or.inl ha)
      · apply ZFSet.mem_powerset.mpr
        intro x hx
        rcases ZFSet.mem_pair.mp hx with rfl | rfl
        · exact ZFSet.mem_union.mpr (Or.inl ha)
        · exact ZFSet.mem_union.mpr (Or.inr hb)
  refine ⟨ZFSet.prod A B, hProd, ?_⟩
  intro X hX
  apply ZFSet.ext
  intro p
  exact (hX p).trans (hProd p).symm

end TratadoAnalisis.Chapter0.ElementarySets
