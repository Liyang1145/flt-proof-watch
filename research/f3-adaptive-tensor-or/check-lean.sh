#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
source3="${RANDOM_OR3_SOURCE:-$here/../f3-randomized-or/RandomOR3.lean}"
source4="${RANDOM_OR4_DIR:-$here/../f3-randomized-or-four}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
jobs="${LEAN_CHECK_JOBS:-4}"
added=(AdaptiveCore TensorGeometry TensorDual AdaptiveTensor)
cp -- "$source3" "$build/RandomOR3.lean"
for m in Data4 Core4 Symmetry4 Geometry4; do
  cp -- "$source4/$m.lean" "$build/$m.lean"
done
for m in "${added[@]}"; do cp -- "$here/$m.lean" "$build/$m.lean"; done
cd -- "$build"
compile() { lean -DwarningAsError=true -o "$1.olean" "$1.lean"; }
lean --version
for m in RandomOR3 Data4 Core4 Symmetry4 Geometry4 AdaptiveCore TensorGeometry TensorDual; do
  compile "$m"
done
compile AdaptiveTensor | tee audits.txt
python3 - <<'PY'
from pathlib import Path
import re
out = Path("audits.txt").read_text()
audits = re.findall(r"depends on axioms: \[(.*?)\]", out)
assert len(audits) == 9, out
for a in audits:
    assert set(a.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, a
PY
printf '%s\n' "${added[@]}" | xargs -P "$jobs" -I '{}' leanchecker -v '{}'
python3 "$here/check.py"
