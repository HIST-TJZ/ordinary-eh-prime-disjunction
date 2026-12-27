import EHReflect
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project := env.constants.toList.filterMap fun (n, c) => do
    let i ← env.getModuleIdxFor? n
    let modName ← env.header.moduleNames[i.toNat]?
    if (`EHReflect).isPrefixOf modName then some (n,c) else none
  let roots := project.filterMap fun (n,c) => if c.isTheorem then some n else none
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for (n,c) in project do
    if c.isPartial && !c.isUnsafe then
      if s.visited.contains n then throwError "Reached from theorem {n}"
      logInfo m!"PARTIAL auxiliary, outside all proof dependencies {n}"
  logInfo "COMPILER ROOTS PASS"
