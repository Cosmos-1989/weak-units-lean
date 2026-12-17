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
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n, c) in env.constants.toList do
    let root := (privateToUserName? n).getD n
    if (`WeakUnits).isPrefixOf root then
      if let .axiomInfo _ := c then throwError "Project axiom {n}"
      if let .thmInfo _ := c then
        if c.isUnsafe then throwError "Unsafe theorem {n}"
        let deps ← collectAxioms n
        for a in deps do
          unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
          unless seen.contains a do seen := seen.push a
        count := count + 1
  if count == 0 then throwError "No proof declarations found"
  logInfo m!"Checked {count} theorem declarations, including auxiliaries. Axioms: {seen}"
LEAN
