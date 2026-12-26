import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run from the isolated build directory used by check_infinite_lean.py.
Load dependencies as usual. Replay the extensions together, so a project
module in this directory cannot be trusted as its own dependency.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "No extension modules")
  let names := args.map String.toName
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for m in names do
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      if !names.contains d.module && !seen.contains d.module then
        deps := deps.push d
        seen := seen.insert d.module
    for ci in data.constants do
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Unsupported declaration {ci.name}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {ci.name}")
      if let .thmInfo _ := ci then theorems := theorems + 1
      if constants.contains ci.name then
        throw (IO.userError s!"Duplicate declaration {ci.name}")
      constants := constants.insert ci.name ci
  let env ← importModules deps {}
  if env.header.moduleNames.any names.contains then
    throw (IO.userError "Unexpected extension module in base environment")
  for (n, _) in constants do
    if env.contains n then throw (IO.userError s!"Already present in base: {n}")
  let checked ← Lean.Environment.replay constants env
  for (n, _) in constants do
    if !checked.contains n then throw (IO.userError s!"Missing after replay: {n}")
  let audit : Lean.CollectAxioms.M Unit := do
    for (n, _) in constants do
      Lean.CollectAxioms.collect n
  let (_, result) := (audit.run checked).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in result.axioms do
    if !allowed.contains ax then
      throw (IO.userError s!"Unexpected axiom in dependency closure: {ax}")
  IO.println s!"Kernel replay passed for {args.length} extension modules"
  IO.println s!"Logical constants: {constants.size}, theorem declarations: {theorems}"
  IO.println s!"Axiom union: {result.axioms}"
