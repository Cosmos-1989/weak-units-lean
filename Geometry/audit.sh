#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ ${1:-} == --cache ]]; then
  # Only fetch the dependency closures of the modules used below.
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Geometry/*.lean \
    | LC_ALL=C sort -u | xargs lake exe cache get
fi
lake build Geometry
lake env leanchecker Geometry
lake env lean --stdin <<'LEAN'
import Lean
import Geometry
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  for (n, c) in env.constants.toList do
    let root := (privateToUserName? n).getD n
    unless (`WeakUnits.Geometry).isPrefixOf root do continue
    match c with
    | .axiomInfo _ => throwError "Project axiom {n}"
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => continue
    if c.isUnsafe then throwError "Unsafe declaration {n}"
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
      unless seen.contains a do seen := seen.push a
  if thms == 0 || defs == 0 then throwError "Geometry is missing"
  logInfo m!"Checked {thms} theorems and {defs} definitions, including auxiliaries. Axioms: {seen}"
LEAN
