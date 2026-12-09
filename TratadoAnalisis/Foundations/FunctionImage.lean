import TratadoAnalisis.Foundations.FunctionSpace

/-!
# Imagen y preimagen de triples conjuntistas

TA-DEF-00021 y TA-PRO-00013 (§§0.6.9–10). Ambas operaciones se
construyen por Separación y usan la evaluación relacional del triple.
La preimagen no requiere que la función sea invertible.
-/

namespace TratadoAnalisis.Foundations.FunctionImage

universe u

open TratadoAnalisis.Foundations.FunctionTriple
open TratadoAnalisis.Foundations.FunctionSpace

/-- La imagen directa de X se separa dentro del codominio B. -/
def functionImage (A B f X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun b => ∃ a ∈ X, FunctionValue A B f a b) B

/-- La preimagen de Y se separa dentro del dominio A. -/
def functionPreimage (A B f Y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun a => ∃ b ∈ Y, FunctionValue A B f a b) A

theorem mem_functionImage_iff {A B f X b : ZFSet.{u}} :
    b ∈ functionImage A B f X ↔ b ∈ B ∧ ∃ a ∈ X, FunctionValue A B f a b :=
  ZFSet.mem_sep

theorem mem_functionPreimage_iff {A B f Y a : ZFSet.{u}} :
    a ∈ functionPreimage A B f Y ↔ a ∈ A ∧ ∃ b ∈ Y, FunctionValue A B f a b :=
  ZFSet.mem_sep

/-- Fórmula por pares del grafo, compatible con la imagen de una familia. -/
theorem functionImage_eq_graph_image {A B f G : ZFSet.{u}}
    (hG : f = functionTriple A B G) (X : ZFSet.{u}) :
    functionImage A B f X =
      ZFSet.sep (fun b => ∃ a ∈ X, ZFSet.pair a b ∈ G) B := by
  apply ZFSet.ext
  intro b
  rw [mem_functionImage_iff, ZFSet.mem_sep]
  refine ⟨?_, ?_⟩
  · rintro ⟨hb, a, ha, hv⟩
    exact ⟨hb, a, ha, (functionValue_iff_graph hG).mp hv⟩
  · rintro ⟨hb, a, ha, hv⟩
    exact ⟨hb, a, ha, (functionValue_iff_graph hG).mpr hv⟩

/-- La preimagen se lee por el par (a,b) de la función original. -/
theorem mem_functionPreimage_graph_iff {A B f G a Y : ZFSet.{u}}
    (hG : f = functionTriple A B G) :
    a ∈ functionPreimage A B f Y ↔ a ∈ A ∧ ∃ b ∈ Y, ZFSet.pair a b ∈ G := by
  rw [mem_functionPreimage_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ha, b, hb, hv⟩
    exact ⟨ha, b, hb, (functionValue_iff_graph hG).mp hv⟩
  · rintro ⟨ha, b, hb, hv⟩
    exact ⟨ha, b, hb, (functionValue_iff_graph hG).mpr hv⟩

/-- La unión distribuye sobre la existencia de un valor en el grafo. -/
theorem functionPreimage_union (A B f Y Z : ZFSet.{u}) :
    functionPreimage A B f (Y ∪ Z) =
      functionPreimage A B f Y ∪ functionPreimage A B f Z := by
  apply ZFSet.ext
  intro a
  rw [ZFSet.mem_union]
  simp only [mem_functionPreimage_iff]
  constructor
  · rintro ⟨ha, b, hb, hv⟩
    rcases ZFSet.mem_union.mp hb with hY | hZ
    · exact Or.inl ⟨ha, b, hY, hv⟩
    · exact Or.inr ⟨ha, b, hZ, hv⟩
  · rintro (⟨ha, b, hb, hv⟩ | ⟨ha, b, hb, hv⟩)
    · exact ⟨ha, b, ZFSet.mem_union.mpr (Or.inl hb), hv⟩
    · exact ⟨ha, b, ZFSet.mem_union.mpr (Or.inr hb), hv⟩

/-- En la intersección, los dos testigos coinciden por funcionalidad. -/
theorem functionPreimage_inter {A B f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (Y Z : ZFSet.{u}) :
    functionPreimage A B f (Y ∩ Z) =
      functionPreimage A B f Y ∩ functionPreimage A B f Z := by
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  apply ZFSet.ext
  intro a
  rw [ZFSet.mem_inter]
  simp only [mem_functionPreimage_iff]
  constructor
  · rintro ⟨ha, b, hb, hv⟩
    obtain ⟨hY, hZ⟩ := ZFSet.mem_inter.mp hb
    exact ⟨⟨ha, b, hY, hv⟩, ⟨ha, b, hZ, hv⟩⟩
  · rintro ⟨⟨ha, b, hb, hv⟩, ⟨_, c, hc, hw⟩⟩
    have he := functionValue_unique hfM ha hv hw
    exact ⟨ha, b, ZFSet.mem_inter.mpr ⟨hb, he.symm ▸ hc⟩, hv⟩

/-- En el complemento relativo, la totalidad garantiza un valor en B y
la funcionalidad excluye que otro valor esté en Y. -/
theorem functionPreimage_complement {A B f : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (Y : ZFSet.{u}) :
    functionPreimage A B f (B \ Y) = A \ functionPreimage A B f Y := by
  have hfM := TA_PRO_00014_mem_functionSpace_iff.mpr hf
  apply ZFSet.ext
  intro a
  rw [ZFSet.mem_sdiff]
  simp only [mem_functionPreimage_iff]
  constructor
  · rintro ⟨ha, b, hb, hv⟩
    refine ⟨ha, ?_⟩
    rintro ⟨_, c, hc, hw⟩
    have he := functionValue_unique hfM ha hv hw
    exact (ZFSet.mem_sdiff.mp hb).2 (he.symm ▸ hc)
  · rintro ⟨ha, hn⟩
    obtain ⟨b, ⟨hb, hv⟩, _⟩ := functionValue_exists_unique hfM ha
    exact ⟨ha, b, ZFSet.mem_sdiff.mpr ⟨hb, fun hy => hn ⟨ha, b, hy, hv⟩⟩, hv⟩

/-- TA-PRO-00013, con las hipótesis de subconjunto y las tres igualdades
tal como aparecen en el tratado. -/
theorem TA_PRO_00013_preimage_laws {A B f Y Z : ZFSet.{u}}
    (hf : IsFunctionTriple A B f) (_hY : Y ⊆ B) (_hZ : Z ⊆ B) :
    functionPreimage A B f (Y ∪ Z) =
      functionPreimage A B f Y ∪ functionPreimage A B f Z ∧
    functionPreimage A B f (Y ∩ Z) =
      functionPreimage A B f Y ∩ functionPreimage A B f Z ∧
    functionPreimage A B f (B \ Y) = A \ functionPreimage A B f Y :=
  ⟨functionPreimage_union A B f Y Z, functionPreimage_inter hf Y Z,
    functionPreimage_complement hf Y⟩

end TratadoAnalisis.Foundations.FunctionImage
