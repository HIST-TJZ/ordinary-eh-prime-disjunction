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

abbrev M := StateRefT Run IO

def emit (n : Name) (d : Declaration) : M Unit := do
  match (← get).kernel.addDeclCore 0 d none with
  | .ok env => modify fun s => {s with kernel := env}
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

def main (_ : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let input ← importModules #[{module := `EHReflect.K91Theorem}] {} 0
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut excluded := 0
  for m in input.header.moduleNames, data in input.header.moduleData do
    if isProject m then
      modules := modules + 1
      IO.println s!"PROJECT MODULE {m}"
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          excluded := excluded + 1
        else
          if c matches .axiomInfo _ then throw <| IO.userError s!"project axiom {c.name}"
          if let some prev := project[c.name]? then
            if prev.type != c.type then throw <| IO.userError s!"inconsistent duplicate {c.name}"
          project := project.insert c.name c
  unless modules == 1300 do throw <| IO.userError s!"unexpected project graph size {modules}"
  let roots := project.toList.map Prod.fst
  let targets := [`StandardProblem.strengthen, `EHReflect.Resolution.thresholdAt_level, `EHReflect.disjunction_of_eventually_not_bad, `EHReflect.Arithmetic.Frozen91.rear_deficit_actual91, `EHReflect.Arithmetic.Frozen91.both_deficit_actual91, `EHReflect.Arithmetic.Frozen91.rankPoly_two_event91, `EHReflect.Arithmetic.Frozen91.rankPoly_four_event91, `EHReflect.Arithmetic.Frozen91.focusEven_event91, `EHReflect.Arithmetic.Frozen91.focusH_event91, `EHReflect.Arithmetic.Frozen91.boundaryX_fixed91, `EHReflect.Arithmetic.Frozen91.boundaryY_fixed91, `EHReflect.Arithmetic.Frozen91.rank3_abs_bound91, `EHReflect.Arithmetic.Frozen91.shiftedSymE_error91, `EHReflect.Arithmetic.Frozen91.compact_K0_event91, `EHReflect.Arithmetic.Frozen91.compact_smallB_event91, `EHReflect.Arithmetic.Frozen91.opponent_actual91, `EHReflect.Arithmetic.Frozen91.local_contradiction91, `EHReflect.MaskFourier91.H4_split_full, `EHReflect.MaskFourier91.mixedH_comp, `EHReflect.MaskFourier91.mixedE_comp, `EHReflect.MaskFourier91.poly_small_sum, `EHReflect.MaskFourier91.allSmall_Hrow, `EHReflect.MaskFourier91.allSmall_Erow, `EHReflect.MaskFourier91.Hsmall_total, `EHReflect.MaskFourier91.Esmall_total, `EHReflect.MaskFourier91.reference_cap91, `EHReflect.MaskFourier91.frozen_reference_cap, `EHReflect.Arithmetic.Frozen91.eventual_not_bad_from_ref91, `EHReflect.Arithmetic.Frozen91.fixed_gap2_from_ref91, `EHReflect.Arithmetic.Frozen91.eventual_not_bad91, `EHReflect.Arithmetic.Frozen91.fixed_gap2_91]
  for n in targets do
    unless project.contains n do throw <| IO.userError s!"missing target {n}"
    let core ← auditClosure input [n]
    IO.println s!"TARGET {n} closure {core.visited.toList.length}, axioms {core.axioms}"
  let total ← auditClosure input roots
  IO.println s!"PROJECT modules {modules} safe declarations {project.size} excluded compiler roots {excluded}"
  IO.println s!"PROJECT closure {total.visited.toList.length}, axioms {total.axioms}"
  IO.println "STAGE8 AXIOM AUDIT PASS (not final empty kernel replay)"
