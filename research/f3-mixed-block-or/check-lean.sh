#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
prior="${ORBIT_DUAL_SOURCE:-$here/../f3-boolean-orbit-dual}"
core="${ADAPTIVE_CORE_SOURCE:-$here/../f3-adaptive-tensor-or/AdaptiveCore.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
dependencies=(OrbitAction SliceLaw OrbitProfiles OrbitDual OrbitTensor
  Slice5Part0 Slice5Part1 Slice5Part2 Slice6Part0 Slice6Part1 Slice6Part2 StrongOrbit)
added=(MixedGeometry MixedDual MixedBounds)
cp -- "$core" "$build/AdaptiveCore.lean"
for m in "${dependencies[@]}"; do cp -- "$prior/$m.lean" "$build/$m.lean"; done
for m in "${added[@]}"; do cp -- "$here/$m.lean" "$build/$m.lean"; done
cd -- "$build"
lean --version
for m in AdaptiveCore "${dependencies[@]}" MixedGeometry MixedDual; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -DwarningAsError=true -o MixedBounds.olean MixedBounds.lean | tee audits.txt
python3 - <<'PY'
from pathlib import Path
import re
out = Path("audits.txt").read_text()
a = re.findall(r"depends on axioms: \[(.*?)\]", out)
assert len(a) == 13, out
assert all(set(x.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for x in a), out
PY
for m in "${added[@]}"; do leanchecker -v "$m"; done
python3 -B "$here/check.py"
