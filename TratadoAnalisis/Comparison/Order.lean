import TratadoAnalisis.Comparison.Descent
import TratadoAnalisis.Dedekind.Order

/-! §§11.5–11.6. La traza y la densidad bastan para reflejar el orden. -/

namespace TratadoAnalisis.Comparison

universe u

open Cauchy Dedekind.Definition Dedekind.Order
open Foundations.FunctionSpace Foundations.FunctionInverse

theorem phi_mono {x y : CauchyQuotient.{u}} (h : x ≤ y) : phi x ⊆ phi y := by
  intro q hq
  have hr := phi_subset x hq
  exact (mem_phi_iff y hr).mpr (lt_of_lt_of_le
    (show rationalEmbedding q hr < x from (mem_phi_iff x hr).mp hq) h)

/-- 11.5.1. Un racional intermedio da un testigo de la inclusión propia. -/
theorem phi_lt_iff (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    x < y ↔ DedLT (phi x) (phi y) := by
  constructor
  · intro h
    obtain ⟨q, hq, hl, hr⟩ := trace_between em h
    refine ⟨⟨phi_mem em x, phi_mem em y, phi_mono h.1⟩, ?_⟩
    intro he
    have hmem : q ∈ phi x := he.symm ▸ (mem_phi_iff y hq).mpr hr
    exact hl.not_ge ((mem_phi_iff x hq).mp hmem).1
  · rintro ⟨h, hne⟩
    rcases CauchyQuotient.le_total em x y with hxy | hyx
    · exact ⟨hxy, fun e => hne (congrArg phi e)⟩
    · exact (hne (TA_THM_00001_zfset_eq_iff_subset.mpr ⟨h.2.2, phi_mono hyx⟩)).elim

theorem phi_proper_subset_iff (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    x < y ↔ phi x ⊂ phi y :=
  (phi_lt_iff em x y).trans (TA_COR_00015_dedLT_iff_proper_subset (phi_mem em x) (phi_mem em y))

/-- 11.5.2. La reflexión se obtiene antes de demostrar inyectividad. -/
theorem phi_le_iff (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    x ≤ y ↔ DedLE (phi x) (phi y) := by
  refine ⟨fun h => ⟨phi_mem em x, phi_mem em y, phi_mono h⟩, ?_⟩
  intro h
  rcases CauchyQuotient.le_total em x y with hxy | hyx
  · exact hxy
  rcases em (y = x) with he | hne
  · exact he ▸ CauchyQuotient.le_refl y
  have hlt := (phi_lt_iff em y x).mp ⟨hyx, hne⟩
  exact (hlt.2 (dedLE_antisymm hlt.1 h)).elim

theorem phi_eq_iff (em : ∀ p : Prop, p ∨ ¬p) (x y : CauchyQuotient.{u}) :
    phi x = phi y ↔ x = y := by
  refine ⟨fun he => CauchyQuotient.le_antisymm ((phi_le_iff em x y).mpr ?_)
    ((phi_le_iff em y x).mpr ?_), congrArg phi⟩
  · rw [he]
    exact dedLE_refl (phi_mem em y)
  · rw [he]
    exact dedLE_refl (phi_mem em y)

theorem phiFunction_domain {x α : ZFSet.{u}}
    (h : FunctionValue cauchyQuotientTA dedekindCutsTA phiFunction x α) :
    x ∈ cauchyQuotientTA := by
  rw [Cauchy.Chapter09NullSequences.cauchyQuotientTA_eq_quotientSet] at h ⊢
  exact (Foundations.RelationalFunctions.functionOfRelation_value_iff.mp h).1

/-- 11.6.1. Inyectividad del mismo triple obtenido por descenso. -/
theorem phiFunction_injective (em : ∀ p : Prop, p ∨ ¬p) :
    InjectiveTriple cauchyQuotientTA dedekindCutsTA phiFunction.{u} := by
  refine ⟨phiFunction_isFunction em, ?_⟩
  intro x y α hx hy
  have rx := (phiFunction_value_iff em ⟨x, phiFunction_domain hx⟩).mp hx
  have ry := (phiFunction_value_iff em ⟨y, phiFunction_domain hy⟩).mp hy
  exact congrArg Subtype.val ((phi_eq_iff em _ _).mp (rx.symm.trans ry))

end TratadoAnalisis.Comparison
