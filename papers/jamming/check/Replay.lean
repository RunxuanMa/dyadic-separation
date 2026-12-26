import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Adapted from scripts/ReplayInfinite.lean in this repository for Paper III.
Load dependencies as usual. Replay in import order in one cumulative kernel environment. A project
module in this directory cannot be trusted as its own dependency.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "No Paper III modules")
  let names := args.map String.toName
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut theorems := 0
  let mut repeats := 0
  for m in names do
    unless m.getRoot == `Jammed do
      throw (IO.userError s!"Unexpected module {m}")
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      if d.module.getRoot == `Jammed && !names.contains d.module then
        throw (IO.userError s!"Unlisted dependency {d.module}")
      if !names.contains d.module && !seen.contains d.module then
        deps := deps.push d
        seen := seen.insert d.module
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"Unsupported declaration {ci.name}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"Placeholder in {ci.name}")
      -- Imported definitions can generate identical equation lemmas in
      -- independent modules. Only identical theorem terms are coalesced.
      if let some prior := constants[ci.name]? then
        match prior, ci with
        | .thmInfo a, .thmInfo b =>
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw (IO.userError s!"Nonidentical theorems with name {ci.name}")
          IO.println s!"Identical theorem reused: {ci.name}"
          repeats := repeats + 1
          continue
        | _, _ => throw (IO.userError s!"Duplicate declaration {ci.name}")
      if let .thmInfo _ := ci then theorems := theorems + 1
      constants := constants.insert ci.name ci
      batch := batch.insert ci.name ci
    batches := batches.push batch
  let env ← importModules deps {}
  if env.header.moduleNames.any names.contains then
    throw (IO.userError "Unexpected extension module in base environment")
  for (n, _) in constants do
    if env.contains n then throw (IO.userError s!"Already present in base: {n}")
  let mut checked := env
  for batch in batches do
    let next ← Lean.Environment.replay batch checked
    -- Preserve every checked declaration, but reset the per-module
    -- elaborator trie. It removes private prefixes from equation lemmas
    -- and would otherwise conflate distinct private names across files.
    checked := Lean.Environment.ofKernelEnv next.toKernelEnv
  for (n, _) in constants do
    if (checked.toKernelEnv.find? n).isNone then throw (IO.userError s!"Missing after replay: {n}")
  let audit : Lean.CollectAxioms.M Unit := do
    for (n, _) in constants do
      Lean.CollectAxioms.collect n
  let (_, result) := (audit.run checked).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in result.axioms do
    if !allowed.contains ax then
      throw (IO.userError s!"Unexpected axiom in dependency closure: {ax}")
  IO.println s!"Repeated identical theorem terms: {repeats}"
  IO.println s!"Kernel replay passed for {args.length} Paper III modules"
  IO.println s!"Logical constants: {constants.size}, theorem declarations: {theorems}"
  IO.println s!"Axiom union: {result.axioms}"
