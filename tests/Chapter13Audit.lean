import Lean
import TratadoAnalisis.Chapter13.Examples
import TratadoAnalisis.Chapter12.Characterization

/-! Capítulo 13. Pruebas de las firmas conjuntistas y de la independencia
de los modelos concretos, junto con el control de axiomas de los dieciséis módulos. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open Naturals.Foundational Naturals.ArithmeticBridge
open Foundations.FunctionSpace Foundations.FunctionTriple Foundations.FunctionComposition
open Foundations.FunctionImage Foundations.RelationalFunctions
open AbstractCompleteness.Manual0008
open Chapter0.SetOrders

section
variable {F : OrderedFieldData.{u}} (a b : RealSeq F) (x y : El F)

example {g : ZFSet.{u}} (hg : g ∈ functionSpace omegaTA F.S) :
    ∃! s : RealSeq F, graph s = g :=
  ⟨evaluate (F := F) hg, graph_evaluate hg, fun _ h => graph_injective (h.trans (graph_evaluate hg).symm)⟩

example (n : Nat) :
    FunctionValue omegaTA F.S (graph (a * b)) (natEncode n) (a n * b n).val :=
  term (a * b) n

example : IsFunctionTriple F.S (functionSpace omegaTA F.S) (constants F) :=
  constants_function F

-- El cambio de un único término conserva el límite, aunque cambia el triple.
example (F : OrderedFieldData.{u}) :
    ∃ s : RealSeq F, graph s ≠ graph (constant (0 : El F)) ∧ Agree s (constant 0) ∧ s ⟶ᵣ 0 := by
  let s : RealSeq F := fun n => if n = 0 then 1 else 0
  have h : Agree s (constant 0) := by
    refine ⟨1, fun n hn => ?_⟩
    exact if_neg (Nat.ne_of_gt hn)
  refine ⟨s, ?_, h, (tends_constant _).congr h.symm⟩
  intro e
  exact (ne_of_gt (pos_one F)) (congrFun (graph_injective e) 0)

example (ha : a ⟶ᵣ x) (hb : b ⟶ᵣ y) :
    Bounded a ∧ a - b ⟶ᵣ x - y ∧ a * b ⟶ᵣ x * y ∧ (fun n => mag (a n)) ⟶ᵣ mag x :=
  ⟨ha.bounded, ha.sub hb, ha.mul hb, ha.absolute⟩

example (h : a ⟶ᵣ x) (hx : x ≠ 0) : Eventual (fun n => a n ≠ 0) := h.nonzero hx

example (h : a ⟶ᵣ x) (s : Selector.{u}) :
    GraphTends (composeTriple omegaTA omegaTA F.S (graph a) s.fn) x := by
  rw [← graph_extract, graph_tends_iff]
  exact Subsequence.tends ⟨s, rfl⟩ h

example (ha : Bounded a) (k : IsCauchy a) (h : Subsequence a b) :
    Bounded b ∧ IsCauchy b := ⟨h.bounded ha, h.cauchy k⟩

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

example (h : Agree a b) (ha : Converges a) (hb : Converges b) :
    limit em ha = limit em hb ∧ limitPoints a = limitPoints b :=
  ⟨limit_congr em ha hb h, h.limitPoints_eq⟩

-- En el intervalo degenerado las dos mitades son recurrentes.
example : bisect em (constant x) (x,x) = (x, midpoint x x) := by
  apply bisect_left
  exact fun N => ⟨N, le_rfl, le_rfl, (midpoint_bounds (le_refl x)).1⟩

example (g : ZFSet.{u}) (h : GraphBounded (dedekindData em) g) :
    ∃ (φ : Selector.{u}) (x : El (dedekindData em)),
      GraphTends (composeTriple omegaTA omegaTA (dedekindData em).S g φ.fn) x :=
  bolzano_triple em (dedekind_completion em).1 h

example (g : ZFSet.{u}) : (∃ x : El (cauchyData.{u} em), GraphTends g x) ↔
    GraphCauchy (cauchyData em) g :=
  cauchy_criterion em (cauchy_completion em).1 g

variable (C : Complete F)
include C

example (h : Rising a) (u : UpperBounded a) :
    ∃ x : El F, IsSupremum F.S (functionImage omegaTA F.S (graph a) omegaTA) F.ord x.val ∧
      a ⟶ᵣ x := by
  rw [range_eq]
  exact ⟨_, upper_spec C u 0, rising_limit em C h u⟩

example (h : IsCauchy a) : upper C h.bounded.1 - lower em C h.bounded.2 ⟶ᵣ 0 ∧
    a ⟶ᵣ limInf em C h.bounded :=
  ⟨width_zero em C h, cauchy_limit em C h⟩

example : Cluster a x ↔ ∀ ε : El F, 0 < ε →
    ∀ N, ∃ n, N ≤ n ∧ mag (a n - x) < ε := cluster_iff_visits em C

example (h : ∀ n, mag (a n) ≤ y) :
    ∃ (φ : Selector.{u}) (x : El F), -y ≤ x ∧ x ≤ y ∧ extract a φ ⟶ᵣ x :=
  bolzano_bound em C h

example (h : Bounded a) :
    IsMinimum (relationGraph F.S F.S F.ord) (limitPoints a) (limInf em C h).val ∧
    IsMaximum (relationGraph F.S F.S F.ord) (limitPoints a) (limSup em C h).val :=
  limitPoints_extrema em C h

example (h : Bounded a) :
    (Converges a ↔ limInf em C h = limSup em C h) ∧
    (Converges a ↔ ∃ v : ZFSet.{u}, limitPoints a = {v}) :=
  convergence_extremes em C h

example (ha : Bounded a) (hb : Bounded b) (h : Agree a b) :
    limInf em C ha = limInf em C hb ∧ limSup em C ha = limSup em C hb :=
  extremes_congr em C ha hb h

example : (half (1 : El F)).val ∉ limitPoints (alternating F) := by
  rw [(alternating_points em C).1, ZFSet.mem_pair]
  rintro (h | h)
  · exact (ne_of_gt (half_pos (pos_one F))) (El.ext h)
  · exact (ne_of_lt (half_lt (pos_one F))) (El.ext h)

example :
    let v := num F 100
    let b := (spike_zero v).bounded
    upper C b.1 0 = v ∧ limInf em C b = 0 ∧ limSup em C b = 0 := by
  have t := spike_extremes em C (num F 100) (numeral_pos F 99).le
  exact ⟨t.1, t.2.2⟩

example : limitPoints (num F) = ∅ := numerals_no_cluster em C

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Sequences", "Eventually", "Estimates", "Limits", "Arithmetic",
    "Extrema", "Monotone", "CauchyCriterion", "Selectors", "Extraction", "Visits",
    "Bisection", "Bolzano", "ExtremeLimits", "RealSequences", "Examples"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter13." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter13." ++ part).toName do
      throwError "Missing Chapter 13 module {part}"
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
  check #[``cauchy_criterion] #[``graph_tends_iff, ``graph_cauchy_iff, ``Tends.cauchy,
    ``width_zero, ``tends_lower, ``tends_upper, ``squeeze, ``limit_unique]
  check #[``bolzano_triple] #[``graph_extract, ``bolzano_weierstrass, ``boxes_unique_point,
    ``boxes_width_zero, ``bisect_spec, ``interval_point, ``cluster_iff_visits, ``least_selector,
    ``picks_unique, ``least_unique, ``radius_zero,
    ``AbstractCompleteness.Equivalences.TA_THM_00039_supremum_iff_intersection_positive]
  check #[``graph_singleton_iff] #[``convergence_extremes, ``limitPoints_extrema, ``cluster_confined,
    ``limInf_cluster, ``limSup_cluster, ``tail_approximation, ``cluster_iff_visits]
  logInfo m!"PASS Chapter 13 dependencies: {roots.size} roots, {modules.size} modules"
