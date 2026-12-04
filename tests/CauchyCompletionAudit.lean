import TratadoAnalisis.Cauchy.Density
import Lean.Elab.Print

/-! Kernel axiom audit of every declaration owned by the new §10.6 modules,
including private helpers, generated equations and type class instances. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `TratadoAnalisis.Cauchy.OrderedCompletion,
    `TratadoAnalisis.Cauchy.Density]
  let allowed : Array Name := #[`propext, `Quot.sound]
  let targetIndices := targets.filterMap env.getModuleIdx?
  unless targetIndices.size == targets.size do
    throwError "A §10.6 module is missing from the audit import closure"
  let names := env.constants.toList.map Prod.fst |>.filter fun n =>
    (env.getModuleIdxFor? n).any targetIndices.contains
  if names.isEmpty then
    throwError "The §10.6 axiom audit selected no declarations"
  let mut bad : Array (Name × Name) := #[]
  for n in names.toArray.qsort Name.lt do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        bad := bad.push (n, a)
    elabCommand (← `(#print axioms $(mkIdent n)))
  unless bad.isEmpty do
    throwError "Forbidden axioms in §10.6 declarations: {bad}"
  logInfo m!"PASS: audited {names.length} declarations in the imported §10.6 modules"
