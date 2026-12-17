#!/usr/bin/env bash
# Run from a fresh Linux checkout with the toolchain pinned by this project.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null || { echo 'Install bubblewrap on Linux first.' >&2; exit 1; }
if [[ -e .lake ]]; then
  echo 'For Comparator, start with a fresh checkout without .lake.' >&2
  exit 1
fi
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$(lean --print-prefix)" "${1:-comparator.json}" <<'PY'
import json
from pathlib import Path
import sys

config = json.loads(Path(sys.argv[3]).read_text())
assert set(config) == {'challenge_module', 'solution_module', 'theorem_names', 'permitted_axioms'}
assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
prefix = Path(sys.argv[2]) / 'bin'
config['external_kernels'] = {
    'nanoda': [str(prefix / 'nanoda_bin')],
    'con-ron': [str(prefix / 'con-ron')],
}
Path(sys.argv[1]).write_text(json.dumps(config) + '\n')
PY
lake comparator --config "$cfg"
