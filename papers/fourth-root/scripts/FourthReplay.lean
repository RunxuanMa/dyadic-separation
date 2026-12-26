import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-! After lake build, run from the project root with
    lake env lean --run scripts/FourthReplay.lean

Read every project object file as data. Load only the external dependencies
into a fresh environment and send the project declarations to Lean's kernel.
Skip three named compiler-generated recursive helpers. Recheck every
repeated auxiliary theorem with the same type under a distinct name.
The logical definition and all proofs are replayed. Reject every other
unsafe or partial declaration. -/

open Lean

/-- Lean's asynchronous front-end indexes names with their private module
prefix removed. Two separately generated private match helpers can therefore
collide when a collection of modules is replayed as one module. Keep their
full original names under a fresh public prefix. Rename constant references
in proof terms, declaration types and definition bodies consistently. -/
def remap (n : Name) : Name :=
  let k := privateToUserName n
  if k != n && ((`Separation.Fourth.raw.match_1).isPrefixOf k ||
      (`Separation.Fourth19.Row.eval.match_1).isPrefixOf k) then
    `FourthReplayPrivate ++ n
  else n

def remapExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n lvls => if remap n == n then none else some (.const (remap n) lvls)
    | _ => none

def refresh (ci : ConstantInfo) : IO ConstantInfo := do
  if remap ci.name == ci.name && !ci.getUsedConstantsAsSet.toList.any (fun n => remap n != n) then
    return ci
  if remap ci.name != ci.name then IO.println s!"Qualifying helper {ci.name}"
  match ci with
  | .thmInfo i => return .thmInfo { i with name := remap i.name, type := remapExpr i.type, value := remapExpr i.value, all := i.all.map remap }
  | .defnInfo i => return .defnInfo { i with name := remap i.name, type := remapExpr i.type, value := remapExpr i.value, all := i.all.map remap }
  | _ => throw (IO.userError s!"Unsupported reference to a private matcher in {ci.name}")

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
  let mut repeated := 0
  for m in modules do
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      if !root.isPrefixOf d.module && !seen.contains d.module then
        deps := deps.push d
        seen := seen.insert d.module
    for ci in data.constants do
      if (ci.isUnsafe || ci.isPartial) && #[`Separation.Deletion.iterate._unsafe_rec,
          `Separation.Fourth.accum._unsafe_rec, `Separation.Fourth.weigh._unsafe_rec].contains ci.name then
        IO.println s!"Excluded compiler-generated executable helper: {ci.name}"
        continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Unsupported declaration {ci.name}, unsafe={ci.isUnsafe}, partial={ci.isPartial}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {ci.name}")
      let ci ← refresh ci
      if let .thmInfo _ := ci then theorems := theorems + 1
      if constants.contains ci.name then
        let some (.thmInfo old) := constants[ci.name]? |
          throw (IO.userError s!"Duplicate non-theorem {ci.name}")
        let .thmInfo fresh := ci |
          throw (IO.userError s!"Duplicate non-theorem {ci.name}")
        if old.type != fresh.type || old.levelParams != fresh.levelParams then
          throw (IO.userError s!"Inconsistent types for {ci.name}")
        repeated := repeated + 1
        let newName := Name.num `FourthVerifiedCopy repeated
        if constants.contains newName then throw (IO.userError "Fresh name collision")
        IO.println s!"Rechecking duplicate theorem {ci.name} as {newName}"
        constants := constants.insert newName (.thmInfo {fresh with name := newName})
      else
        constants := constants.insert ci.name ci
  let env ← importModules deps {}
  if env.header.moduleNames.any root.isPrefixOf then
    throw (IO.userError "Unexpected project import in base environment")
  for (n, _) in constants do
    if env.contains n then throw (IO.userError s!"Already present in base environment: {n}")
  IO.println s!"Project modules: {modules.size - 1} plus the root module"
  IO.println s!"Logical constants: {constants.size} including {theorems} theorem declarations"
  (← IO.getStdout).flush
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
