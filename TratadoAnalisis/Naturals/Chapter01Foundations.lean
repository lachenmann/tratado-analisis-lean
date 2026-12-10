import TratadoAnalisis.Naturals.Recursion

/-!
# Puentes fundacionales del capítulo 1

Estos puentes recuperan las formulaciones conjuntistas del manuscrito. Usan
el núcleo inductivo y los grafos ya construidos, sin elegir representantes
ni valores y sin recurrir al producto cartesiano de mathlib.
-/

namespace TratadoAnalisis.Naturals.Chapter01Foundations

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.Recursion

/-- §1.1.10: todo subconjunto inductivo de `omegaTA` es `omegaTA`. -/
theorem omegaTA_set_induction {A : ZFSet.{u}}
    (hA : A ⊆ omegaTA) (h0 : (∅ : ZFSet.{u}) ∈ A)
    (hs : ∀ n ∈ A, succ n ∈ A) : A = omegaTA := by
  have hMin := omegaTA_minimal A ⟨h0, hs⟩
  apply ZFSet.ext
  intro n
  exact ⟨fun hn => hA hn, fun hn => hMin hn⟩

/-- §1.3.1: el grafo restringido es la intersección con el producto
cartesiano fundacional, como igualdad de conjuntos. -/
theorem restrictGraphFoundational_eq_inter (f C B : ZFSet.{u}) :
    restrictGraphFoundational f C B = f ∩ cartesianProductFoundational C B := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hf, c, hc, b, hb, rfl⟩ := ZFSet.mem_sep.mp hz
    exact ZFSet.mem_inter.mpr ⟨hf, mem_cartesianProductFoundational.mpr ⟨hc, hb⟩⟩
  · intro hz
    rcases ZFSet.mem_inter.mp hz with ⟨hf, hprod⟩
    exact ZFSet.mem_sep.mpr ⟨hf, (ZFSet.mem_sep.mp hprod).2⟩

/-- §1.3.2: los valores en el subdominio determinan un único grafo
funcional de restricción. La tipificación de ambos grafos excluye elementos
que no sean pares de las coordenadas requeridas. -/
theorem restrictGraphFoundational_exists_unique {A B C f : ZFSet.{u}}
    (hC : C ⊆ A) (hf : IsFuncFoundational A B f) :
    ∃! g : ZFSet.{u},
      IsFuncFoundational C B g ∧
      ∀ c ∈ C, ∀ b ∈ B, ZFSet.pair c b ∈ g ↔ ZFSet.pair c b ∈ f := by
  have hRestr := TA_PRO_00024_restriction_foundational hC hf
  have hPairs : ∀ c ∈ C, ∀ b ∈ B,
      ZFSet.pair c b ∈ restrictGraphFoundational f C B ↔ ZFSet.pair c b ∈ f := by
    intro c hc b hb
    rw [restrictGraphFoundational_eq_inter]
    exact ⟨fun h => (ZFSet.mem_inter.mp h).1, fun h =>
      ZFSet.mem_inter.mpr ⟨h, mem_cartesianProductFoundational.mpr ⟨hc, hb⟩⟩⟩
  refine ⟨restrictGraphFoundational f C B, ⟨hRestr, hPairs⟩, ?_⟩
  intro g hg
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨c, hc, b, hb, rfl⟩ := hg.1.1 z hz
    exact (hPairs c hc b hb).mpr ((hg.2 c hc b hb).mp hz)
  · intro hz
    obtain ⟨c, hc, b, hb, rfl⟩ := hRestr.1 z hz
    exact (hg.2 c hc b hb).mpr ((hPairs c hc b hb).mp hz)

end TratadoAnalisis.Naturals.Chapter01Foundations
