import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
Standalone audit, outside the project import graph. No EHReflect declaration
is imported into the destination environment. The input environment serves
only as a source of kernel terms and module provenance.
-/
open Lean

def isProject (m : Name) : Bool := (`EHReflect).isPrefixOf m || m == `Calibrate51 || m == `K497BadMass || m == `K497Contract || m == `K497DBarrier || m == `K497DContract || m == `K497DWeighted || m == `K497LocalActual || m == `K497LocalSide || m == `K497Moment || m == `K497Monomial || m == `K497PositiveFine || m == `K497SuperSolution || m == `K497Weighted || m == `PositiveBridge

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-! Full dependency replay. A kernel environment has no elaborator namespace
index, so private auxiliary names from distinct modules keep their full
identity. Every insertion below calls Kernel.Environment.addDeclCore. -/
namespace FromZero

structure Run where
  kernel : Kernel.Environment
  busy : NameSet := {}
  inserted : Nat := 0

abbrev M := StateRefT Run IO

def emit (n : Name) (d : Declaration) : M Unit := do
  match (← get).kernel.addDeclCore 0 d none with
  | .ok env =>
    modify fun s => {s with kernel := env, inserted := s.inserted + 1}
    let i := (← get).inserted
    if i % 1000 == 0 then
      IO.println s!"KERNELED INSERTIONS {i}: {n}"
      (← IO.getStdout).flush
  | .error err => throw <| IO.userError s!"rejected {n}: {← err.toMessageData {} |>.toString}"

def fetch (input : Kernel.Environment) (n : Name) : M ConstantInfo := do
  let some c := input.find? n | throw <| IO.userError s!"unknown dependency {n}"
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"non-kernel dependency {n}"
  return c

partial def build (input : Kernel.Environment) (n : Name) : M Unit := do
  if (← get).busy.contains n || ((← get).kernel.find? n).isSome then return
  let c ← fetch input n
  modify fun s => {s with busy := s.busy.insert n}
  match c with
  | .inductInfo v =>
    for m in v.all do modify fun s => {s with busy := s.busy.insert m}
    let mut types : Array InductiveType := #[]
    for m in v.all do
      let .inductInfo w ← fetch input m | throw <| IO.userError s!"bad family {m}"
      for dep in w.type.getUsedConstantsAsSet do build input dep
      let mut constructors : Array Constructor := #[]
      for cn in w.ctors do
        let .ctorInfo ctor ← fetch input cn | throw <| IO.userError s!"bad constructor {cn}"
        for dep in ctor.type.getUsedConstantsAsSet do build input dep
        constructors := constructors.push {name := cn, type := ctor.type}
      types := types.push {name := m, type := w.type, ctors := constructors.toList}
    emit n (.inductDecl v.levelParams v.numParams types.toList false)
    for m in v.all do modify fun s => {s with busy := s.busy.erase m}
  | .ctorInfo v => build input v.induct
  | .recInfo v => for m in v.all do build input m
  | .quotInfo _ =>
    build input `Eq
    if !(← get).kernel.quotInit then emit n .quotDecl
  | _ =>
    for m in c.getUsedConstantsAsSet do build input m
    match c with
    | .thmInfo v => emit n (.thmDecl v)
    | .defnInfo v => emit n (.defnDecl v)
    | .opaqueInfo v => emit n (.opaqueDecl v)
    | .axiomInfo v =>
      unless allowed.contains n do throw <| IO.userError s!"forbidden axiom {n}"
      emit n (.axiomDecl v)
    | _ => throw <| IO.userError s!"unhandled {n}"
  modify fun s => {s with busy := s.busy.erase n}

def replay (input : Environment) (names : NameSet) (empty : Environment) : IO Environment := do
  if empty.header.trustLevel != 0 || !empty.constants.toList.isEmpty then
    throw <| IO.userError "initial environment is not empty with trust zero"
  let (_, s) ← StateRefT'.run (s := ({kernel := empty.toKernelEnv} : Run)) do
    for n in [`Nat, `Bool, `Eq, `Quot, `String] do
      if names.contains n then build input.toKernelEnv n
    for n in names do build input.toKernelEnv n
  unless s.busy.isEmpty do throw <| IO.userError "unfinished stack"
  for n in names do
    let some c := input.toKernelEnv.find? n | throw <| IO.userError s!"missing input {n}"
    let some d := s.kernel.find? n | throw <| IO.userError s!"missing output {n}"
    match c, d with
    | .ctorInfo v, .ctorInfo w => if v != w then throw <| IO.userError s!"changed constructor {n}"
    | .recInfo v, .recInfo w => if v != w then throw <| IO.userError s!"changed recursor {n}"
    | _, _ => pure ()
  IO.println s!"Total constants in rebuilt kernel = {s.kernel.constants.toList.length}"
  return Environment.ofKernelEnv s.kernel

end FromZero

def auditClosure (input : Environment) (roots : List Name) : IO CollectAxioms.State := do
  let (_, s) := ((roots.forM CollectAxioms.collect).run input).run {}
  for n in s.visited do
    let some c := input.checked.get.find? n | throw <| IO.userError s!"missing {n}"
    if c.isPartial || c.isUnsafe then throw <| IO.userError s!"unsafe dependency {n}"
  for ax in s.axioms do
    unless allowed.contains ax do throw <| IO.userError s!"unexpected axiom {ax}"
  return s

/-! Export a machine-readable graph for a second traversal. The edge
rule is that of Lean.Util.CollectAxioms. IDs are deterministically
allocated by the iteration order of the ordered set of names. -/

def children (c : ConstantInfo) : NameSet :=
  match c with
  | .quotInfo _ | .axiomInfo _ => {}
  | .ctorInfo _ | .recInfo _ => c.type.getUsedConstantsAsSet
  | _ => c.getUsedConstantsAsSet

def label : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def graph (input : Environment) (allNames : NameSet) : IO Unit := do
  let names := allNames.toList.toArray
  let mut id : Std.HashMap Name Nat := {}
  for i in [:names.size] do id := id.insert names[i]! i
  IO.FS.withFile "dependencies.tsv" .write fun file => do
    file.putStrLn "id\tkind\tmodule\tname\tdirect_dependencies"
    for i in [:names.size] do
      let n := names[i]!
      let some ci := input.toKernelEnv.find? n | throw <| IO.userError s!"unknown {n}"
      let some mid := input.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
      let m := input.header.moduleNames[mid.toNat]!
      let mut edges : Array String := #[]
      for dep in children ci do
        let some j := id[dep]? | throw <| IO.userError s!"unlisted edge {n} to {dep}"
        edges := edges.push (toString j)
      let csv := String.intercalate "," edges.toList
      file.putStrLn s!"{i}\t{label ci}\t{m}\t{n}\t{csv}"
    file.flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.contains "all" && args.contains "graph" do throw <| IO.userError "this audit requires all graph (empty trust zero)"
  let target := `EHReflect.Arithmetic.Frozen91.fixed_gap2_91
  let target2 := `EHReflect.Arithmetic.Frozen91.eventual_not_bad91
  let input ← importModules #[{module := `EHReflect.K91Theorem}] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut outside : Array Import := #[]
  let mut modules := 0
  let mut excluded := 0
  for m in input.header.moduleNames, data in input.header.moduleData do
    if isProject m then
      modules := modules + 1
      for im in data.imports do
        unless isProject im.module || im.runtimeOnly ||
            outside.any (fun i => i.module == im.module) do outside := outside.push im
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          excluded := excluded + 1
        else
          if c matches .axiomInfo _ then throw <| IO.userError s!"project axiom {c.name}"
          if let some prev := project[c.name]? then
            if prev.type != c.type then throw <| IO.userError s!"inconsistent duplicate {c.name}"
          project := project.insert c.name c
  unless project.contains target do throw <| IO.userError "cannot find target theorem"
  let roots := project.toList.map Prod.fst
  let core ← auditClosure input [target]
  let core2 ← auditClosure input [target2]
  let total ← auditClosure input roots
  unless modules == 1300 && project.size == 17174 && core.visited.toList.length == 60501 &&
      core2.visited.toList.length == 60207 && total.visited.toList.length == 68996 do
    throw <| IO.userError "unexpected root graph counts"
  IO.println s!"{target2} closure = {core2.visited.toList.length}, axioms = {core2.axioms}"
  let used := roots.filter (fun n => core.visited.contains n)
  IO.println s!"Project modules = {modules}, unique safe declarations = {project.size}, excluded compiler roots = {excluded}"
  IO.println s!"{target} closure = {core.visited.toList.length}, project ancestors including theorem = {used.length}"
  IO.println s!"Total closure = {total.visited.toList.length}, axioms = {total.axioms}"
  if args.contains "graph" then graph input total.visited
  let mut declarations := project
  let mut dest ← mkEmptyEnvironment 0
  if args.contains "all" then
    for n in total.visited do
      let some c := input.checked.get.find? n | throw <| IO.userError s!"missing {n}"
      declarations := declarations.insert n c
    IO.println "Destination = empty trust-zero kernel environment"
  else
    dest ← importModules outside {} 0
    for m in dest.header.moduleNames do
      if isProject m then throw <| IO.userError s!"project already imported {m}"
    IO.println s!"Destination = only external imports, trust = {dest.header.trustLevel}"
  unless dest.header.trustLevel == 0 do throw <| IO.userError "nonzero trust level"
  for (n, _) in declarations do
    if dest.contains n then throw <| IO.userError s!"already present {n}"
  IO.println s!"Rechecking {declarations.size} declarations"
  (← IO.getStdout).flush
  let checked ← if args.contains "all" then FromZero.replay input total.visited dest else Environment.replay declarations dest
  for (n, c) in declarations do
    let some d := checked.checked.get.find? n | throw <| IO.userError s!"not replayed {n}"
    if d.type != c.type || d.value? true != c.value? true then
      throw <| IO.userError s!"different term for {n}"
  let final ← auditClosure checked [target]
  let final2 ← auditClosure checked [target2]
  unless final2.visited.toList == core2.visited.toList do
    throw <| IO.userError "second target closure mismatch"
  IO.println s!"Rechecked {target2} axioms = {final2.axioms}"
  let allFinal ← auditClosure checked roots
  if final.visited.toList != core.visited.toList || allFinal.visited.toList != total.visited.toList then
    throw <| IO.userError "closure mismatch"
  IO.println s!"Rechecked {target} axioms = {final.axioms}"
  IO.println "REPLAY PASS"
