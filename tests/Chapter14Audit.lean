import Lean
import TratadoAnalisis.Chapter14.RealSeries
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 14. Firmas de uso, casos frontera e inspección de las pruebas
de los módulos de series, incluidas las declaraciones auxiliares. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14
open Naturals.Foundational Naturals.ArithmeticBridge Naturals.Recursion
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionComposition
open Foundations.FunctionInverse Foundations.RelationalFunctions

section
variable {F : OrderedFieldData.{u}} (a b : RealSeq F) (x y : El F)

example (n : Nat) : sums a (n+1) - sums a n = a (n+1) := recover a n

example (n m : Nat) : sums a n + block a n m = sums a m := block_join a n m

example {g : ZFSet.{u}} (h : g ∈ sequences F) :
    FunctionValue (sequences F) (sequences F) (onSequences (@sums F)) g (graph (sums (evaluate h))) :=
  partial_sums_value h

example : FunctionValue (convergentSeries F) F.S (sumMap F) (graph a) x.val ↔
    sums a ⟶ᵣ x := sum_value

-- Un único término inicial puede cambiar la suma sin cambiar la cola.
example : SumsTo (fun n => if n = 0 then x else 0) x := by
  let s : RealSeq F := fun n => if n = 0 then x else 0
  have h : sums s 0 = x := by rw [sums_zero]; exact if_pos (show (0 : Nat) = 0 from rfl)
  have t := finite_sum (a := s) (N := 0) (fun n hn => if_neg (Nat.ne_of_gt hn))
  rwa [h] at t

example (F : OrderedFieldData.{u}) :
    FunctionValue (cartesianProductFoundational F.S omegaTA) F.S (powerMap F)
      (ZFSet.pair F.z (natEncode 0)) F.o := power_value (0 : El F) 0

example (n : Nat) : AtIndex (indexMap.{u} dyad) n (dyad n) := index_value dyad n

example : BijectiveTriple omegaTA omegaTA (indexMap.{u} shuffle) ∧
    permute a (index_bijective shuffle_bijective) = reorder a shuffle :=
  ⟨index_bijective shuffle_bijective, permute_index a shuffle_bijective⟩

example (n : Nat) : (1-x) * sums (powers x) n = 1 - powers x (n+1) :=
  geometric_identity x n

example (F : OrderedFieldData.{u}) : Diverges (powers (-1 : El F)) := by
  apply divergence
  apply large_diverges
  rw [mag_neg, mag_one]

example (F : OrderedFieldData.{u}) :
    Nonneg (sparse F) ∧ Summable (condensed (sparse F)) ∧ Diverges (sparse F) :=
  ⟨sparse_nn F, sparse_example F⟩

example {f : Nat → Nat} (p : Function.Bijective f) (h : SumsTo a x)
    (k : SumsTo (magnitudes a) y) :
    SumsTo (reorder a f) x ∧ SumsTo (magnitudes (reorder a f)) y :=
  rearrangement p h k

example {g : ZFSet.{u}} (p : BijectiveTriple omegaTA omegaTA g)
    (h : SumsTo a x) (k : SumsTo (magnitudes a) y) :
    graph (permute a p) = composeTriple omegaTA omegaTA F.S (graph a) g ∧
    SumsTo (permute a p) x ∧ SumsTo (magnitudes (permute a p)) y :=
  ⟨permute_graph a p, triple_rearrangement p h k⟩

example {f : Nat → Nat} (p : Function.Bijective f) {N : Nat} (k : ∀ n, N ≤ n → f n = n)
    (h : SumsTo a x) : SumsTo (reorder a f) x := finite_support p k h

variable (em : ∀ p : Prop, p ∨ ¬p)

example : quo em x 0 = 0 := quo_zero em x

include em in
example (F : OrderedFieldData.{u}) : IsFunctionTriple (convergentSeries F) F.S (sumMap F) :=
  sum_function em F

include em in
example (a : RealSeq (dedekindData.{u} em)) : Summable a ↔ SmallBlocks a :=
  series_cauchy em (dedekind_completion em).1

include em in
example (a : RealSeq (cauchyData.{u} em)) : Summable a ↔ SmallBlocks a :=
  series_cauchy em (cauchy_completion em).1

variable (C : Complete F)
include em C

example (g : ZFSet.{u}) (h : g ∈ sequences F) :
    g ∈ convergentSeries F ↔ GraphCauchy F (graph (sums (evaluate h))) :=
  graph_series_cauchy em C h

example (h : mag x < 1) : SumsTo (powers x) (recip (1-x) (gap_ne h)) :=
  geometric_sum em C h

example (p : Nonneg a) (k : Nonneg b) (h : Eventual (fun n => 0 < b n))
    (v : 0 < x) (t : quotient em a b ⟶ᵣ x) : Summable a ↔ Summable b :=
  limit_comparison em C p k h v t

example (p : Nonneg a) (h : Falling a) : Summable a ↔ Summable (condensed a) :=
  condensation em C p h

example : radius F ⟶ᵣ 0 ∧ Diverges (radius F) ∧ Conditional (alternate (radius F)) :=
  ⟨radius_zero em C, harmonic_condensation em C, alternating_harmonic em C⟩

example (h : 0 ≤ x) (n : Nat) :
    FunctionValue (rootDomain F) F.S (rootMap em C)
      (ZFSet.pair (natEncode (n+1)) x.val) (root em C h n).val ∧
    powers (root em C h n) (n+1) = x := ⟨root_value em C h n, (root_spec em C h n).2⟩

example (h : 0 ≤ x) (n : Nat) : root em C (power_nn h (n+1)) n = x :=
  root_power em C h n

example : Diverges (constant (1 : El F)) ∧ Summable (powers (halfUnit F)) ∧
    quotient em (radius F) (constant 1) ⟶ᵣ 0 ∧ Diverges (radius F) := by
  obtain ⟨d, ⟨_, s⟩, r⟩ := zero_comparison_examples em C
  exact ⟨d, s, r⟩

example (n : Nat) :
    roots em C a 0 = 0 ∧ powers (roots em C a (n+1)) (n+1) = mag (a (n+1)) :=
  ⟨rfl, roots_pow em C a n⟩

example (h : EventuallyNonzero a) (t : ratios em a ⟶ᵣ x) :
    roots em C a ⟶ᵣ x ∧ TestResult a x :=
  ⟨ratio_root_limit em C h t, ratio_test em C h t⟩

example (h : Bounded (roots em C a)) :
    (limSup em C h < 1 → Absolute a) ∧ (1 < limSup em C h → ¬ a ⟶ᵣ 0 ∧ Diverges a) :=
  (limsup_test em C h).2

example : (AtBoundary em C (radius F) ∧ Diverges (radius F)) ∧
    (AtBoundary em C (telescopic F) ∧ SumsTo (telescopic F) 1 ∧ Absolute (telescopic F)) :=
  boundary_examples em C

example :
    SumsTo (paired F) 0 ∧ Conditional (paired F) ∧ Function.Bijective shuffle ∧
    ∃ y : El F, 0 < y ∧ SumsTo (reorder (paired F) shuffle) y := by
  obtain ⟨v, p, t⟩ := shuffled_limit em C
  exact ⟨(paired_conditional em C).1, (paired_conditional em C).2, shuffle_bijective,
    v, lt_of_lt_of_le (halfUnit_pos F) p, t⟩

example (p : Nonneg b) (h : Falling b) (s : SumsTo (alternate b) x) (n : Nat) :
    mag (x - sums (alternate b) n) ≤ b (n+1) :=
  (leibniz_remainder em C p h s n).2.2

example : Nonneg (gaps F) ∧ gaps F ⟶ᵣ 0 ∧ ¬ Falling (gaps F) ∧
    Diverges (alternate (gaps F)) := gaps_example em C

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Series", "Blocks", "Geometric", "Comparison", "Condensation",
    "Absolute", "PowerBounds", "Roots", "RootMap", "RootLimits", "RootTest", "Ratio",
    "Boundary", "FiniteRanges", "Rearrangements", "Permutations", "Shuffle", "Leibniz",
    "Remainders", "RealSeries"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter14." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter14." ++ part).toName do
      throwError "Missing Chapter 14 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 14 module"
  for n in roots.qsort Name.lt do
    for ax in ← collectAxioms n do
      unless #[`propext, `Quot.sound].contains ax do throwError "{n} uses {ax}"
    elabCommand (← `(#print axioms $(mkIdent n)))
  -- Además de las firmas se inspeccionan los cuerpos de las pruebas locales.
  let check := fun (group required : Array Name) => do
    let mut pending := group
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner.startsWith "Mathlib.Data.Real." || n == `Real || n.toString.startsWith "Real." ||
          owner.startsWith "TratadoAnalisis.Bridges." || owner.startsWith "TratadoAnalisis.Cauchy." ||
          owner.startsWith "TratadoAnalisis.Comparison." ||
          owner.startsWith "TratadoAnalisis.Chapter7_0010." ||
          owner == "TratadoAnalisis.Chapter12.Characterization" ||
          n == ``Dedekind.Definition.dedekindCutsTA then
        throwError "Unexpected dependency {n} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some decl := env.find? n | throwError "Cannot inspect {n}"
        for dep in decl.getUsedConstantsAsSet do
          pending := pending.push dep
    for n in required do
      unless visited.contains n do throwError "Missing dependency {n} in {group[0]!}"
  check roots #[]
  check #[``series_cauchy] #[``small_blocks, ``cauchy_iff, ``width_zero]
  check #[``sum_function] #[``sumMap, ``limit_unique]
  check #[``geometric_sum] #[``geometric_identity, ``powers_zero, ``falling_limit]
  check #[``limit_comparison] #[``quotient_bounds, ``quo_cancel, ``compare_eventual]
  check #[``harmonic_diverges] #[``block_lower, ``small_blocks, ``radius_double]
  check #[``harmonic_condensation] #[``condensation, ``condensation_bounds, ``chunk_bounds,
    ``telescope, ``nonneg_iff, ``terms_zero]
  check #[``absolute_summable] #[``block_triangle, ``series_cauchy]
  check #[``power_value] #[``powers, ``descend_value]
  check #[``root_value] #[``root_exists, ``pos_part_sup, ``power_variation, ``small_step]
  check #[``ratio_root_limit] #[``ratio_upper, ``ratio_lower, ``ratio_step,
    ``upper_roots, ``lower_roots, ``const_root_limit]
  check #[``limsup_test] #[``tends_upper, ``upper_le, ``root_upper_test, ``geometric_iff]
  check #[``boundary_examples] #[``harmonic_ratio_limit, ``telescopic_ratio_limit,
    ``harmonic_diverges, ``telescopic_sum, ``ratio_root_limit]
  check #[``triple_rearrangement] #[``finite_values, ``finite_preimages, ``permute_at,
    ``captured_sum, ``tail_estimate, ``finite_identity, ``block_triangle]
  check #[``changed_sum] #[``paired_conditional, ``shuffle_bijective, ``shuffled_blocks,
    ``harmonic_rising, ``harmonic_bounds, ``interlace_three]
  check #[``leibniz_remainder] #[``leibniz, ``odd_le_even, ``even_falling, ``odd_rising,
    ``rising_limit, ``interlace]
  logInfo m!"PASS Chapter 14 dependencies: {roots.size} roots, {modules.size} modules"
