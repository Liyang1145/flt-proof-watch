#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
core="${ADAPTIVE_CORE_SOURCE:-$here/../f3-adaptive-tensor-or/AdaptiveCore.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
jobs="${LEAN_CHECK_JOBS:-1}"
base=(OrbitAction SliceLaw OrbitProfiles)
slices=(Slice5Part0 Slice5Part1 Slice5Part2 Slice6Part0 Slice6Part1 Slice6Part2)
tail=(OrbitDual OrbitTensor StrongOrbit)
cp -- "$core" "$build/AdaptiveCore.lean"
for m in "${base[@]}" "${slices[@]}" "${tail[@]}"; do cp -- "$here/$m.lean" "$build/$m.lean"; done
cd -- "$build"
compile() { lean -DwarningAsError=true -o "$1.olean" "$1.lean"; }
export -f compile
lean --version
compile AdaptiveCore
for m in "${base[@]}"; do compile "$m"; done
printf '%s\n' "${slices[@]}" | xargs -P "$jobs" -I '{}' bash -c 'compile "$1"' _ '{}'
for m in OrbitDual OrbitTensor; do compile "$m"; done
compile StrongOrbit | tee audits.txt
python3 - <<'PY'
from pathlib import Path
import re
out = Path("audits.txt").read_text()
audits = re.findall(r"depends on axioms: \[(.*?)\]", out)
assert len(audits) == 13, out
for a in audits:
    assert set(a.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, a
PY
printf '%s\n' "${base[@]}" "${slices[@]}" "${tail[@]}" | xargs -P "$jobs" -I '{}' leanchecker -v '{}'
python3 -B "$here/check.py"
