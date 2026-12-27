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
  for (n, c) in env.constants.toList do
    let root := (privateToUserName? n).getD n
    unless (`WeakUnits).isPrefixOf root do continue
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
  if thms == 0 || defs == 0 then throwError "Missing proof declarations"
  logInfo m!"Checked {thms} theorems and {defs} definitions, including auxiliaries. Compiler tag readers excluded: {indices}. Axioms: {seen}"
LEAN
