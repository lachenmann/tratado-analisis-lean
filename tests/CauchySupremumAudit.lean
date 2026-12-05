import TratadoAnalisis.Cauchy.BisectionCompletion
import Lean.Elab.Print

/-! Kernel axiom audit of every declaration owned by the new §10.5 modules,
including private helpers, generated equations and type class instances. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `TratadoAnalisis.Cauchy.Algebra,
    `TratadoAnalisis.Cauchy.Archimedean,
    `TratadoAnalisis.Cauchy.NestedIntervals,
    `TratadoAnalisis.Cauchy.SupremumBoundary,
    `TratadoAnalisis.Cauchy.BisectionCompletion]
  let allowed : Array Name := #[`propext, `Quot.sound]
  let targetIndices := targets.filterMap env.getModuleIdx?
  unless targetIndices.size == targets.size do
    throwError "A §10.5 module is missing from the audit import closure"
  unless targetIndices.size == targets.size do
    throwError "The §10.5 axiom audit is missing one or more target modules"
  let names := env.constants.toList.map Prod.fst |>.filter fun n =>
    (env.getModuleIdxFor? n).any targetIndices.contains
  if names.isEmpty then
    throwError "The §10.5 axiom audit selected no declarations"
  let mut bad : Array (Name × Name) := #[]
  for n in names.toArray.qsort Name.lt do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        bad := bad.push (n, a)
    elabCommand (← `(#print axioms $(mkIdent n)))
  unless bad.isEmpty do
    throwError "Forbidden axioms in §10.5 declarations: {bad}"
  logInfo m!"PASS: audited {names.length} declarations in the imported §10.5 modules"
