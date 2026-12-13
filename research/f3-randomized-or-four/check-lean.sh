#!/usr/bin/env bash
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$here"
source3="${RANDOM_OR3_SOURCE:-$here/../f3-randomized-or/RandomOR3.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
jobs="${LEAN_CHECK_JOBS:-4}"

compile() {
  local src="$1" name="${2:-${1%.lean}}"
  lean -DwarningAsError=true -o "$build/$name.olean" "$src"
}
lean --version
cp -- "$source3" "$build/RandomOR3.lean"
(cd -- "$build" && compile RandomOR3.lean)
compile Data4.lean
compile Core4.lean
shards=(Cases4_0 Cases4_1 Cases4_2 Cases4_3 Cases4_4 Cases4_5)
export build
printf '%s\n' Symmetry4 "${shards[@]}" | xargs -P "$jobs" -I '{}' bash -euc   'lean -DwarningAsError=true -o "$build/$1.olean" "$1.lean"' _ '{}'
compile Coverage4.lean
compile Geometry4.lean
compile RandomOR4.lean | tee "$build/audits.txt"
python3 - "$build/audits.txt" <<'PY'
from pathlib import Path
import re
import sys
p = Path(sys.argv[1])
audits = re.findall(r"depends on axioms: \[(.*?)\]", p.read_text())
assert len(audits) == 7, p.read_text()
for a in audits:
    assert set(a.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, a
PY
printf '%s\n' RandomOR3 Data4 Core4 Symmetry4 "${shards[@]}" Coverage4 Geometry4 RandomOR4 |
  xargs -P "$jobs" -I '{}' leanchecker -v '{}'
python3 check.py
