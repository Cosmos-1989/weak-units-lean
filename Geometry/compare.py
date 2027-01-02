#!/usr/bin/env python3
"""Check the Geometry selection or replay the numbered results in a local build."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PROJECT = Path(__file__).resolve().parent
# The primitive targets and additional quotient constants of Lake 4.37.0.
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
    "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()


def run(args, **kwargs):
    return subprocess.run(args, cwd=PROJECT, check=True, **kwargs)


def tool_directory():
    prefix = run(["lean", "--print-prefix"], stdout=subprocess.PIPE, text=True)
    return Path(prefix.stdout.strip()) / "bin"


def exports(out, path=PROJECT / "comparator.json"):
    config = json.loads(path.read_text(encoding="utf8"))
    if sorted(config["permitted_axioms"]) != ["Classical.choice", "Quot.sound", "propext"]:
        raise ValueError("Unexpected axiom list")
    tools = tool_directory()
    names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *config["theorem_names"],
             *config["permitted_axioms"], *PRIMITIVES]
    run(["lake", "build", config["challenge_module"], config["solution_module"]])
    for key in ("challenge_module", "solution_module"):
        with (out / key).open("xb") as stream:
            run(["lake", "env", tools / "leanexport", config[key], "--", *names], stdout=stream)
    config["external_kernels"] = {"con-ron": [str(tools / "con-ron")],
                                  "nanoda": [str(tools / "nanoda_bin")]}
    (out / "judge.json").write_text(json.dumps(config), encoding="utf8")


def read_results(stream):
    """Use just the names resolved and checked by Lean against both reading guides."""
    markers = []
    prefix = "WEAK_UNITS_RESULTS "
    for line in stream:
        if line.startswith(prefix):
            markers.append(json.loads(line[len(prefix):]))
        else:
            print(line, end="", flush=True)
    if len(markers) != 1 or not isinstance(markers[0], list):
        raise ValueError("Expected one list of declarations from the geometry audit")
    principals, names = markers[0]
    if (len(principals) != 39 or len(set(principals)) != 39
            or not set(principals) <= set(names) or names != sorted(set(names))
            or not all(name.startswith("WeakUnits.") for name in names)):
        raise ValueError("Expected the complete selection including 39 distinct principal declarations")
    return names


def check_contents(path, names, axioms):
    """Read back the selected declarations and all axioms in Lean 4.37's export format."""
    table = {0: ""}
    found, used = set(), set()
    with path.open("rb") as data:
        for line in data:
            # Indexed names use string components, never numeric indices.
            if b'"in":' in line:
                row = json.loads(line)
                part = row.get("str")
                if "in" in row and isinstance(part, dict) and part["pre"] in table:
                    parent = table[part["pre"]]
                    table[row["in"]] = (parent + "." if parent else "") + part["str"]
            elif line.startswith((b'{"thm":', b'{"def":', b'{"axiom":')):
                kind, info = next(iter(json.loads(line).items()))
                name = table.get(info["name"])
                if kind == "axiom":
                    used.add(name)
                elif name in names:
                    found.add(name)
    if found != names or not used <= axioms:
        raise ValueError(f"Missing {names - found}, unexpected axioms {used - axioms}")
    print(f"Read back {len(found)} indexed declarations. Axioms used {sorted(used)}.", flush=True)


def replay_results(out, names):
    """Check the indexed declarations themselves, independently of the statement selections."""
    tools = tool_directory()
    axioms = ["propext", "Quot.sound", "Classical.choice"]
    proof = out / "results.ndjson"
    with proof.open("xb") as stream:
        run(["lake", "env", tools / "leanexport", "Geometry", "WeakUnits", "--",
             "Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names, *axioms, *PRIMITIVES],
            stdout=stream)
    check_contents(proof, set(names), set(axioms))
    config = out / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(proof), "permitted_axioms": axioms,
        "unpermitted_axiom_hard_error": True, "num_threads": 1,
        "nat_extension": True, "string_extension": True,
    }), encoding="utf8")
    for kernel, args in (("con-ron", ["--verified", "--jobs=1", proof]),
                         ("nanoda_bin", [config]),
                         ("leanchecker", ["--silent", "--from-export", proof])):
        print(f"Replaying the indexed declarations with {kernel}", flush=True)
        run([tools / kernel, *args])
        print(f"{kernel} accepted the indexed declarations.", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        if sys.argv[1:] == ["--results"]:
            replay_results(out, read_results(sys.stdin))
        elif len(sys.argv) == 1:
            if not shutil.which("bwrap"):
                raise SystemExit("Install bubblewrap on Linux before running the Geometry comparison.")
            configs = [PROJECT / "comparator.json", *sorted((PROJECT / "comparator").glob("*.json"))]
            for path in configs:
                print(f"Checking {path.relative_to(PROJECT)}", flush=True)
                with tempfile.TemporaryDirectory(dir=out) as step:
                    current = Path(step)
                    exports(current, path)
                    run(["lake", "comparator", "--config", current / "judge.json",
                         "--challenge-from-export", current / "challenge_module",
                         "--solution-from-export", current / "solution_module"])
        else:
            raise SystemExit("Run compare.py without options or use ./Geometry/audit.sh --results")
