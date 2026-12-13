import Lean
import Matching

/-!
# Axiom audit for the entire local library

This file intentionally uses plain imports outside Lean's module system
to load the private declarations of every source module. We select by
*originating module*, independently of the declaration's namespace.
The audit covers kernel constants, including auxiliary declarations.
It also checks that the root import reaches every local proof source.
-/

open Lean

private def sourceModules : IO (Array Name) := do
  let root : System.FilePath := "Matching.lean"
  unless ← root.pathExists do
    throw (IO.userError "Run the audit from the repository root.")
  let mut names := #[`Matching]
  for file in ← (System.FilePath.mk "Matching").walkDir do
    if file.extension == some "lean" then
      names := names.push ((file.withExtension "").components.foldl Name.str .anonymous)
  return names

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let modules := env.header.modules.filter (fun m => (`Matching).isPrefixOf m.module)
  for name in sources do
    unless modules.any (fun m => m.module == name) do
      throwError "Source module {name} is missing from the root import."
  let mut checked : NameSet := {}
  let mut dependencies : NameSet := {}
  let mut theorems := 0
  let mut privateDecls := 0
  for m in modules do
    let modName := m.module
    unless sources.contains modName do
      throwError "No local source for imported project module {modName}."
    unless m.hasData && m.importAll do
      throwError "The full private data for {modName} were not loaded."
    let some idx := env.getModuleIdx? modName
      | throwError "Missing module index for {modName}."
    let some md := env.header.moduleData[idx]?
      | throwError "Missing module data for {modName}."
    for ci in md.constants do
      let name := ci.name
      unless (env.toKernelEnv.find? name).isSome do
        throwError "Kernel declaration {name} from {modName} is unavailable."
      if let .axiomInfo _ := ci then
        throwError "Project axiom {name} declared in {modName}."
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {modName} depends on the disallowed axiom {ax}."
        dependencies := dependencies.insert ax
      unless checked.contains name do
        if ci.isTheorem then theorems := theorems + 1
        if isPrivateName name then privateDecls := privateDecls + 1
        checked := checked.insert name
  let count := checked.toArray.size
  if count == 0 || theorems == 0 then
    throwError "The audit found no theorem declarations."
  let used := dependencies.toArray.qsort Name.lt
  IO.println s!"Audited {count} distinct kernel declarations in {modules.size} project modules."
  IO.println s!"Included {theorems} theorem declarations and {privateDecls} private declarations."
  IO.println s!"Axiom dependencies: {String.intercalate ", " (used.toList.map toString)}"
