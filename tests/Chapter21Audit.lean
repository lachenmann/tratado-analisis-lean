import Lean
import TratadoAnalisis.Chapter21.Riemann

/-! Capítulo 21. Casos de control, dependencias y axiomas. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter18
open TratadoAnalisis.Chapter21

open Foundations.IndexedFamily

section
variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a b c : El F}

example (f : RFun D) (ha : a ∈ D) : HasIntegral f a a 0 := integral_singleton f ha

example : ¬ ∃ z, z ∈ partitionSet a a := fun h => (lt_irrefl a) (partitions_iff.mp h)

example (p q : Partition a b) (e : ∀ x, p.Node x ↔ q.Node x) : p.code = q.code :=
  (p.code_eq_iff q).mpr e

example (p : Partition a b) (f : RFun (closedSegment a b)) :
    ∃ τ ∈ tagSet p, ∃! s, TaggedValue f p τ s := by
  obtain ⟨τ,h⟩ := tagSet_nonempty p
  exact ⟨τ,h,tag_value f Set.Subset.rfl h⟩

example (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (f : RFun D) (h : a ≤ b) (s : closedSegment a b ⊆ D) (hc : Cont f) :
    Integrable f a b := integrable_cont em C h s hc

example (em : ∀ p : Prop, p ∨ ¬p) (ac : a < c) (cb : c ≤ b) :
    HasIntegral (stepFun em a b c) a b (b-c) := step_integral em ac cb

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Algebra", "Comparison", "Continuity", "Core", "Criterion", "Darboux",
    "Exact", "ExactAlgebra", "Examples", "Intervals", "Mesh", "Monotone", "Nodes",
    "PartitionCodes", "Partitions", "Refinement", "Riemann", "Tagged", "Variation"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter21." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter21." ++ part).toName do
      throwError "Missing Chapter 21 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 21 module"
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
      if n == ``CountableChoice then
        throwError "Unexpected countable choice in {group[0]!}"
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner.startsWith "Mathlib.Data.Real." || n == `Real || n.toString.startsWith "Real." ||
          owner.startsWith "TratadoAnalisis.Bridges." ||
          (owner.startsWith "TratadoAnalisis.Cauchy." &&
            owner != "TratadoAnalisis.Cauchy.RationalEnumeration") ||
          owner.startsWith "TratadoAnalisis.Comparison." ||
          owner.startsWith "TratadoAnalisis.Chapter7_0010." ||
          owner == "TratadoAnalisis.Chapter12.Characterization" ||
          n == `TratadoAnalisis.Dedekind.Definition.dedekindCutsTA then
        throwError "Unexpected dependency {n} from {owner}"
      if owner.startsWith "TratadoAnalisis." then
        let some decl := env.find? n | throwError "Cannot inspect {n}"
        for dep in decl.getUsedConstantsAsSet do
          pending := pending.push dep
    for n in required do
      unless visited.contains n do throwError "Missing dependency {n} in {group[0]!}"
  check roots #[]
  check #[``partitionSet_iff] #[``partition_of_nodes, ``Partition.code_mem]
  check #[``Partition.code_eq_iff] #[``listTriple_inj, ``Partition.nodes_unique]
  check #[``tag_value] #[``TaggedValue.unique, ``Labelled.change]
  check #[``tagged_graph] #[``tagged_iff_labelled, ``TaggedValue.mem]
  check #[``step_integral] #[``step_integral_left, ``exact_constant]
  check #[``integrable_cont] #[``integrable_uniform]
  check #[``HasIntegral.unique] #[``HasIntegral.determine]
  logInfo m!"PASS Chapter 21 dependencies: {roots.size} roots, {modules.size} modules"
