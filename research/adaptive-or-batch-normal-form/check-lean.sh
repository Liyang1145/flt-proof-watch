#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
core="${ADAPTIVE_CORE_SOURCE:-$here/../f3-adaptive-tensor-or/AdaptiveCore.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cp -- "$core" "$build/AdaptiveCore.lean"
cp -- "$here/BatchCore.lean" "$here/BatchFrontier.lean" "$build/"
cd -- "$build"
lean --version
lean -DwarningAsError=true -o AdaptiveCore.olean AdaptiveCore.lean
lean -DwarningAsError=true -o BatchCore.olean BatchCore.lean
lean -DwarningAsError=true -o BatchFrontier.olean BatchFrontier.lean | tee audit.txt
python3 - <<'PY'
from pathlib import Path
import re
out = Path("audit.txt").read_text()
a = re.findall(r"depends on axioms: \[(.*?)\]", out)
assert len(a) == 12, out
assert all(set(x.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for x in a), out
PY
leanchecker -v BatchCore
leanchecker -v BatchFrontier
python3 -B "$here/check.py"
