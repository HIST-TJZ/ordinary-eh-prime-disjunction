import EHReflect
import Lean.Util.CollectAxioms
open Lean Elab Command

def isProject (m : Name) : Bool := (`EHReflect).isPrefixOf m || m == `Calibrate51 || m == `K497BadMass || m == `K497Contract || m == `K497DBarrier || m == `K497DContract || m == `K497DWeighted || m == `K497LocalActual || m == `K497LocalSide || m == `K497Moment || m == `K497Monomial || m == `K497PositiveFine || m == `K497SuperSolution || m == `K497Weighted || m == `PositiveBridge
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project := env.constants.toList.filterMap fun (n, c) => do
    let i ← env.getModuleIdxFor? n
    let modName ← env.header.moduleNames[i.toNat]?
    if isProject modName then some (n,c) else none
  let roots := project.filterMap fun (n,c) => if c.isTheorem then some n else none
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for (n,c) in project do
    if c.isPartial && !c.isUnsafe then
      if s.visited.contains n then throwError "Reached from theorem {n}"
      logInfo m!"PARTIAL auxiliary, outside all proof dependencies {n}"
  logInfo "COMPILER ROOTS PASS"
