#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Solution
lake env leanchecker WeakUnits
lake env lean --stdin <<'LEAN'
import Lean
import Solution
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  let mut indices : Nat := 0
  -- Use the defining module, since equation lemmas can have another namespace.
  let mut modules : Std.HashSet Name := {}
  let mut constantNames : Std.HashSet Name := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`WeakUnits).isPrefixOf modName || modName == `Solution do continue
    modules := modules.insert modName
    for c in data.constants do
      let n := c.name
      if constantNames.contains n then continue
      constantNames := constantNames.insert n
      -- The code generator supplies an unsafe tag reader for each indexed inductive.
      -- Its kernel definition is checked along with every other safe declaration.
      if c.isUnsafe && n == (n.getPrefix.getPrefix ++ `ctorIdx._impl) then
        unless (env.find? n.getPrefix).isSome do throwError "Missing index {n.getPrefix}"
        indices := indices + 1
        continue
      match c with
      | .axiomInfo _ => throwError "Project axiom {n}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | _ => continue
      if c.isUnsafe then throwError "Unsafe declaration {n}"
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
        unless seen.contains a do seen := seen.push a
  let root : System.FilePath := "WeakUnits"
  for file in ← root.readDir do
    unless file.path.extension == some "lean" do continue
    let stem := (file.fileName.dropSuffix ".lean").toString
    unless modules.contains (Name.str `WeakUnits stem) do
      throwError "Module {file.fileName} missing from audit imports"
  if thms == 0 || defs == 0 then throwError "Missing proof declarations"
  logInfo m!"Checked {thms} theorems and {defs} definitions, including auxiliaries across {modules.size} modules. Compiler tag readers excluded: {indices}. Axioms: {seen}"
LEAN
