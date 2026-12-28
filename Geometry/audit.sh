#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ ${1:-} == --cache ]]; then
  # Only fetch the dependency closures of the modules used below.
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Geometry/*.lean \
    | LC_ALL=C sort -u | xargs lake exe cache get
fi
lake build Geometry weak-units/WeakUnits
lake env leanchecker Geometry
lake env lean --stdin <<'LEAN'
import Lean
import WeakUnits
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
  -- Compare the ordered list with the numbering of the published paper.
  let counts := [3,3,4,3,2,1,4,1,2,4,2,3,1,2,2]
  let wanted := counts.zipIdx.flatMap fun (size, i) =>
    (List.range size).map fun j => s!"{i + 1}.{j + 1}"
  let index ← IO.FS.readFile "../COVERAGE.md"
  let mut refs : Array (String × String × String) := #[]
  for row in index.splitOn "\n" do
    unless row.startsWith "| " && row.contains " | [" do continue
    let [label, links, _] := (row.drop 2).toString.splitOn " | "
      | throwError "Malformed paper index entry {row}"
    let [_, number] := label.splitOn " " | throwError "Malformed result label {label}"
    let link := ((links.drop 1).toString.splitOn ")").head!
    let [decl, path] := link.splitOn "](" | throwError "Malformed link {link}"
    unless path.endsWith ".lean" && (← System.FilePath.pathExists ("../" ++ path)) do
      throwError "Missing module file {path}"
    let mod := if path.startsWith "Geometry/" then (path.drop 9).toString else path
    refs := refs.push (number, decl, (mod.dropSuffix ".lean").toString.replace "/" ".")
  unless refs.toList.map Prod.fst == wanted do throwError "Wrong paper numbering"
  let names := Std.HashSet.ofList (refs.toList.map fun r => r.2.1)
  let mut found : Std.HashSet (String × String) := {}
  for (n, c) in env.constants.toList do
    unless n.isStr && names.contains n.getString! do continue
    unless c matches .thmInfo _ | .defnInfo _ do continue
    let some idx := env.getModuleIdxFor? n | continue
    found := found.insert (n.getString!, env.header.moduleNames[idx.toNat]!.toString)
  for (number, decl, mod) in refs do
    unless found.contains (decl, mod) do throwError "No {decl} in {mod} for {number}"
  logInfo m!"Verified the first declaration link for each of {refs.size} numbered results."
LEAN
