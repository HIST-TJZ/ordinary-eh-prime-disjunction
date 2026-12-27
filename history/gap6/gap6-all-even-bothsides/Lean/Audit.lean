import EHReflect
import Lean.Util.CollectAxioms
open Lean Elab Command
/-! Collect dependencies in the kernel environment, sharing the visited set over every declaration. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project := env.constants.toList.filterMap fun (n, c) => do
    let i ← env.getModuleIdxFor? n
    let modName ← env.header.moduleNames[i.toNat]?
    if (`EHReflect).isPrefixOf modName then some (n,c) else none
  let decls := project.filterMap fun (n,c) => if c.isUnsafe then none else some n
  let thms := project.filterMap fun (n,c) => if c.isTheorem then some n else none
  if decls.isEmpty then throwError "no project declarations detected"
  let (_, result) := ((decls.forM CollectAxioms.collect).run env).run {}
  let (_, proofs) := ((thms.forM CollectAxioms.collect).run env).run {}
  let allowed := [ `propext, `Classical.choice, `Quot.sound ]
  for ax in result.axioms ++ proofs.axioms do
    unless allowed.contains ax do throwError "unapproved transitive dependency {ax}"
  logInfo m!"Kernel declarations checked = {decls.length}"
  logInfo m!"Theorems checked separately = {thms.length}"
  logInfo m!"Theorem dependencies = {proofs.axioms}"
  logInfo m!"Compiler-generated unsafe roots excluded = {project.length - decls.length}"
  logInfo m!"Kernel dependencies = {result.axioms}"
  logInfo "AUDIT PASS"
