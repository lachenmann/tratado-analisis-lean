import Lean
import TratadoAnalisis.Chapter22.Calculus

/-! Capítulo 22. Casos de control, dependencias y axiomas. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter18 TratadoAnalisis.Chapter19
open TratadoAnalisis.Chapter22

open Foundations.IndexedFamily
open TratadoAnalisis.Chapter21

section
variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a b c : El F}

example (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (h : a ≤ b) :
    HasIntegral (inclusion (closedSegment a b)) a b (half (b*b-a*a)) :=
  integral_identity em C h

example (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F) (h : a < b) (f : RFun (closedSegment a b)) (hf : Cont f)
    (t : Integrable f a b) (q : Point (closedSegment a b)) :
    Deriv (accum em C t) q (f q) :=
  accum_deriv em C t (interval_acc em h q) (hf q)

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Accumulation", "Calculus", "Examples", "Fundamental", "Newton", "Parts", "Step", "Substitution"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter22." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter22." ++ part).toName do
      throwError "Missing Chapter 22 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 22 module"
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
  check #[``newton_leibniz] #[``primitive_bracket]
  check #[``accum_injective] #[``accum_deriv, ``accum_oscillation]
  check #[``round_trip] #[``substitution_cont]
  check #[``integral_identity] #[``by_parts]
  logInfo m!"PASS Chapter 22 dependencies: {roots.size} roots, {modules.size} modules"
