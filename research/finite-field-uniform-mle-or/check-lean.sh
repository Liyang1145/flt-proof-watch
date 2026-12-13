#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
previous="${ADAPTIVE_CORE_SOURCE:-$here/../f3-adaptive-tensor-or/AdaptiveCore.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
modules=(CubeSupport RootWitness UniformSampling OneQueryMinimax AdaptiveField)
cp -- "$previous" "$build/AdaptiveCore.lean"
for m in "${modules[@]}"; do cp -- "$here/$m.lean" "$build/$m.lean"; done
cd -- "$build"
lean --version
lean -DwarningAsError=true -o AdaptiveCore.olean AdaptiveCore.lean
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done | tee audits.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path("audits.txt").read_text(encoding="utf-8")
a=re.findall(r"depends on axioms: \[(.*?)\]", s)
assert len(a)==11, s
assert all(set(x.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for x in a), a
PY
printf '%s\n' "${modules[@]}" | xargs -P "${LEAN_CHECK_JOBS:-3}" -I '{}' leanchecker -v '{}'
python3 "$here/check.py"
