import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-! After lake build, run from the project root with
    lake env lean --run scripts/KernelReplay.lean

Read every project object file as data. Load only the external dependencies
into a fresh environment and send the project declarations to Lean's kernel.
Lean generates one executable helper for the recursive iterator.
The logical definition and all proofs are replayed. Reject every other
unsafe or partial declaration. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Separation
  let mut modules := #[root]
  for entry in ← (System.FilePath.mk "Separation").readDir do
    if entry.path.extension == some "lean" then
      modules := modules.push (root ++ (entry.fileName.dropRight 5).toName)
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for m in modules do
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      if !root.isPrefixOf d.module && !seen.contains d.module then
        deps := deps.push d
        seen := seen.insert d.module
    for ci in data.constants do
      if (ci.isUnsafe || ci.isPartial) && ci.name == `Separation.Deletion.iterate._unsafe_rec then
        IO.println s!"Excluded compiler-generated executable helper: {ci.name}"
        continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Unsupported declaration {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {ci.name}")
      if let .thmInfo _ := ci then theorems := theorems + 1
      if constants.contains ci.name then
        throw (IO.userError s!"Duplicate declaration {ci.name}")
      constants := constants.insert ci.name ci
  let env ← importModules deps {}
  if env.header.moduleNames.any root.isPrefixOf then
    throw (IO.userError "Unexpected project import in base environment")
  for (n, _) in constants do
    if env.contains n then throw (IO.userError s!"Already present in base environment: {n}")
  IO.println s!"Project modules: {modules.size - 1} plus the root module"
  IO.println s!"Logical constants: {constants.size} including {theorems} theorem declarations"
  let checked ← Lean.Environment.replay constants env
  for (n, _) in constants do
    if !checked.contains n then throw (IO.userError s!"Missing after replay: {n}")
  IO.println "Kernel replay passed. All logical constants are present in the reconstructed environment."

  let audit : Lean.CollectAxioms.M Unit := do
    for (n, _) in constants do
      Lean.CollectAxioms.collect n
  let (_, result) := (audit.run checked).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in result.axioms do
    if !allowed.contains ax then
      throw (IO.userError s!"Unexpected axiom in project dependency closure: {ax}")
  IO.println s!"Axiom union across all logical declarations: {result.axioms}"
