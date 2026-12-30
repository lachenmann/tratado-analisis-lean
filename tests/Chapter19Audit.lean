import Lean
import TratadoAnalisis.Chapter19.Differentiation

/-! Capítulo 19. Casos de control, dependencias y axiomas. -/

set_option autoImplicit false

universe u
open TratadoAnalisis TratadoAnalisis.Chapter12 TratadoAnalisis.Chapter13
open TratadoAnalisis.Chapter14 TratadoAnalisis.Chapter15 TratadoAnalisis.Chapter16
open TratadoAnalisis.Chapter17 TratadoAnalisis.Chapter18 TratadoAnalisis.Chapter19

open Foundations.IndexedFamily

section
variable {F : OrderedFieldData.{u}} {D : Set (El F)} {a b c : El F}

example (em : ∀ p : Prop, p ∨ ¬p) (p : Point D) (ha : p.val ∈ derived D) :
    Deriv (D := D) (fun z => z.val*z.val) p (p.val+p.val) := deriv_square em p ha

example (em : ∀ p : Prop, p ∨ ¬p) (f : RFun D) (p : Point D) (h : Deriv f p a) : ContAt f p := h.cont em

example (f : RFun D) (p : Point D) (hn : p.val ∉ derived D) :
    ¬ DifferentiableAt f p := fun ⟨_,h⟩ => hn h.acc

end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #["Algebra", "Approximation", "Core", "Differentiation", "Examples", "Gap", "Inverse", "Lateral", "Rules"]
  let mut found : NameSet := {}
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner.toString.startsWith "TratadoAnalisis.Chapter19." then
      found := found.insert owner
      roots := roots.push n
  for part in modules do
    unless found.contains ("TratadoAnalisis.Chapter19." ++ part).toName do
      throwError "Missing Chapter 19 module {part}"
  unless found.size == modules.size do
    throwError "Unexpected Chapter 19 module"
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
  check #[``derivative_characterization] #[``derivative_spec, ``first_order_iff, ``Deriv.cont]
  check #[``inverse_compact_deriv] #[``inverse_deriv, ``inverse_cont]
  check #[``compact_counterexample] #[``inverse_zero_slope]
  logInfo m!"PASS Chapter 19 dependencies: {roots.size} roots, {modules.size} modules"
