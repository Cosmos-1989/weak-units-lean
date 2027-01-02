#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

cache=false
replay=false
for flag in "$@"; do
  case "$flag" in
    --cache) cache=true ;;
    --results) replay=true ;;
    *) echo "Usage: $0 [--cache] [--results]" >&2; exit 2 ;;
  esac
done

if "$cache"; then
  # Only fetch the dependency closures of the modules used below.
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Geometry/*.lean \
    | LC_ALL=C sort -u | xargs lake exe cache get
fi
lake build Geometry weak-units/WeakUnits
lake env leanchecker Geometry

audit_declarations() {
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
  -- Use the defining module, since equation lemmas can have another namespace.
  let mut modules : Std.HashSet Name := {}
  let mut constantNames : Std.HashSet Name := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`Geometry).isPrefixOf modName do continue
    modules := modules.insert modName
    for c in data.constants do
      let n := c.name
      if constantNames.contains n then continue
      constantNames := constantNames.insert n
      match c with
      | .axiomInfo _ => throwError "Project axiom {n}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | _ => continue
      if c.isUnsafe then throwError "Unsafe declaration {n}"
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
        unless seen.contains a do seen := seen.push a
  let root : System.FilePath := "Geometry"
  for file in ← root.readDir do
    unless file.path.extension == some "lean" do continue
    let stem := (file.fileName.dropSuffix ".lean").toString
    unless modules.contains (Name.str `Geometry stem) do
      throwError "Module {file.fileName} missing from audit imports"
  if thms == 0 || defs == 0 then throwError "Geometry is missing"
  logInfo m!"Checked {thms} theorems and {defs} definitions, including auxiliaries across {modules.size} modules. Axioms: {seen}"
  -- Match both the numbering and the kind of each item in v1.
  let sections := ["TTT", "LLL", "LTLL", "LLP", "LL", "L", "DLLP", "L",
    "LL", "LELL", "LT", "LLP", "L", "LP", "PC"]
  let mut wanted : Array String := #[]
  for sectionKinds in sections, i in [:sections.length] do
    for code in sectionKinds.toList, j in [:sectionKinds.length] do
      let word := match code with
        | 'T' => "Theorem"
        | 'L' => "Lemma"
        | 'P' => "Proposition"
        | 'C' => "Corollary"
        | 'E' => "Example"
        | 'D' => "Definition"
        | _ => "Invalid"
      wanted := wanted.push s!"{word} {i+1}.{j+1}"
  let index ← IO.FS.readFile "../COVERAGE.md"
  let mut labels : Array String := #[]
  let mut links : Nat := 0
  let mut references : Nat := 0
  let mut selected : Std.HashSet Name := {}
  let mut indexed : Std.HashMap (String × String × String) (Array String) := {}
  for row in index.splitOn "\n" do
    unless row.startsWith "| " do continue
    if row.startsWith "| Result " || row.startsWith "| --- " then continue
    let [label, entries, _] := (row.drop 2).toString.splitOn " | "
      | throwError "Malformed paper index entry {row}"
    labels := labels.push label
    unless entries.startsWith "[" do throwError "Missing reference for {label}"
    let principal := ((entries.drop 1).toString.splitOn "](").head!
    let mut first := true
    for part in (row.splitOn "](").drop 1 do
      let [path, title] := ((part.splitOn ")").head!).splitOn " \""
        | throwError "Missing declarations for {label}: {part}"
      unless path.endsWith ".lean" && title.endsWith "\"" &&
          (← System.FilePath.pathExists ("../" ++ path)) do
        throwError "Bad link for {label}: {path}"
      let file := if path.startsWith "Geometry/" then (path.drop 9).toString else path
      let modName := ((file.dropSuffix ".lean").toString.replace "/" ".").toName
      let mut inLink : Std.HashSet Name := {}
      for ref in (title.dropEnd 1).toString.splitOn ", " do
        let [kind, fullName] := ref.splitOn " " | throwError "Malformed reference {ref}"
        let n := fullName.toName
        unless (`WeakUnits).isPrefixOf n && !n.isInternal && n.toString == fullName do
          throwError "Expected a public project declaration at {ref}"
        if inLink.contains n then throwError "Duplicate reference {ref}"
        inLink := inLink.insert n
        let some info := env.find? n | throwError "Unknown declaration {n} in {label}"
        let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
        let actual := env.header.moduleNames[idx.toNat]!
        unless actual == modName do throwError "{n} is in {actual}, expected {modName}"
        match kind, info with
        | "theorem", .thmInfo _ | "def", .defnInfo _ => pure ()
        | _, _ => throwError "Wrong declaration kind for {ref}"
        if first then
          unless n.getString! == principal do throwError "Wrong first declaration for {label}"
          first := false
        selected := selected.insert n
        references := references + 1
        let key := (label, path, n.getString!)
        let group := indexed.getD key #[]
        unless group.contains fullName do
          indexed := indexed.insert key (group.push fullName)
      links := links + 1
    if first then throwError "No declarations for {label}"
  unless labels == wanted do throwError "Wrong paper numbering or result kind {labels}"
  logInfo m!"Verified {references} declaration references in {links} links for {labels.size} numbered entries."
  let guide ← IO.FS.readFile "../RESULTS.md"
  let mut routed : Array String := #[]
  let mut principals : Array String := #[]
  for row in guide.splitOn "\n" do
    unless row.startsWith "| " do continue
    if row.startsWith "| Result " || row.startsWith "| --- " then continue
    let [label, entry, _, check] := (row.drop 2).toString.splitOn " | "
      | throwError "Malformed guide row {row}"
    routed := routed.push label
    let [short, file] := entry.splitOn "]("
      | throwError "Malformed declaration link for {label}"
    let name := ((short.drop 2).dropEnd 1).toString
    let path := (file.dropEnd 1).toString
    let some names := indexed[(label, path, name)]?
      | throwError "Guide points outside the indexed proof of {label}: {path}, {name}"
    -- The two lemmas are stated separately for two-arrows and three-arrows.
    let count := if label == "Lemma 4.1" || label == "Lemma 4.2" then 2 else 1
    unless names.size == count do throwError "Unexpected number of declarations for {label}"
    for n in names do
      if principals.contains n then throwError "Repeated principal declaration {n}"
      principals := principals.push n
    if check != "— |" then
      unless check.startsWith "[" && check.endsWith ") |" do
        throwError "Malformed challenge list for {label}"
      let items := ((check.drop 1).dropEnd 3).toString.splitOn "), ["
      for item in items do
        let [title, filename] := item.splitOn "]("
          | throwError "Malformed challenge link for {label}"
        unless !title.isEmpty && filename.endsWith "Challenge.lean" &&
            (← System.FilePath.pathExists ("../" ++ filename)) do
          throwError "Missing independent statement for {label}: {filename}"
  unless routed == wanted do throwError "Guide and paper differ in order or numbering"
  logInfo m!"Verified {principals.size} principal declarations for {routed.size} numbered entries."
  -- The two remarks count in the paper as well. A proof must have exactly
  -- the declared, closed proposition as its type, with no further premises.
  let mut checkedItems : Nat := 0
  for label in wanted ++ #["Remark 5.3","Remark 9.3"] do
    let [_, num] := label.splitOn " " | throwError "Malformed result {label}"
    let suffix := num.replace "." "_"
    let target := Name.str `WeakUnits.Paper ("item_" ++ suffix)
    let proof := Name.str `WeakUnits.Paper ("check_" ++ suffix)
    let some (.defnInfo prop) := env.find? target | throwError "Missing proposition {target}"
    let some (.thmInfo result) := env.find? proof | throwError "Missing theorem {proof}"
    unless prop.type == mkSort .zero && !prop.value.isConst && result.type.isConstOf target do
      throwError "Expected {target} : Prop and {proof} : {target}"
    let some ci := env.getModuleIdxFor? target | throwError "No module for {target}"
    let some pi := env.getModuleIdxFor? proof | throwError "No module for {proof}"
    let statementModule := env.header.moduleNames[ci.toNat]!.toString
    let proofModule := env.header.moduleNames[pi.toNat]!.toString
    unless statementModule.endsWith "Claims" && proofModule == statementModule.replace "Claims" "Checks" do
      throwError "Separate statement and proof modules required for {label}"
    selected := (selected.insert target).insert proof
    checkedItems := checkedItems + 1
  logInfo m!"Checked {checkedItems} closed paper propositions and their proof types, including both remarks."
  -- Replay the actual comparison theorems alongside the library statements.
  let mut configs := #[System.FilePath.mk "comparator.json"]
  for f in ← (System.FilePath.mk "comparator").readDir do
    if f.path.extension == some "json" then configs := configs.push f.path
  let mut compared : Nat := 0
  for cfg in configs do
    let data ← ofExcept <| Json.parse (← IO.FS.readFile cfg)
    let names : Array String ← ofExcept <| data.getObjValAs? (Array String) "theorem_names"
    for name in names do
      let n := name.toName
      let some (.thmInfo _) := env.find? n | throwError "Missing comparison proof {n}"
      selected := selected.insert n
      compared := compared + 1
  logInfo m!"Included {compared} comparison theorems from {configs.size} Geometry configurations."
  logInfo m!"Resolved {selected.size} distinct indexed declarations for replay."
  if (← IO.getEnv "WEAK_UNITS_REPLAY_RESULTS") == some "1" then
    let names := (selected.toArray.map Name.toString).qsort (· < ·)
    IO.println ("WEAK_UNITS_RESULTS " ++ (toJson (principals, names)).compress)
LEAN
}

if "$replay"; then
  export WEAK_UNITS_REPLAY_RESULTS=1
  audit_declarations | python3 compare.py --results
else
  audit_declarations
fi
