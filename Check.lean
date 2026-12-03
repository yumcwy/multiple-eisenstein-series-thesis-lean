import Thesis
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check kernel dependencies of declarations originating in this project. -/
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Thesis).isPrefixOf (env.header.moduleNames[idx.toNat]!) do continue
    if info.isTheorem || info matches .axiomInfo _ then
      let deps ← collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "{name} depends on unapproved axiom {dep}"
      count := count + 1
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked kernel axiom dependencies of {count} project declarations."
