#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cp -- "$here/KarpArithmetic.lean" "$here/SharpKarp.lean" "$build/"
cd -- "$build"
lean --version
if [[ -n "${UPSTREAM_DEF_SOURCE:-}" ]]; then
  test "$(git hash-object "$UPSTREAM_DEF_SOURCE")" = 28def87577cee2426f3336fbb578d87ab386ad61
  mkdir -p PEqualNP/Defs
  cp -- "$UPSTREAM_DEF_SOURCE" PEqualNP/Defs/CircuitLowerBounds.lean
  lean -o PEqualNP/Defs/CircuitLowerBounds.olean PEqualNP/Defs/CircuitLowerBounds.lean
fi
lean -DwarningAsError=true -o KarpArithmetic.olean KarpArithmetic.lean | tee audit-a.txt
lean -DwarningAsError=true -o SharpKarp.olean SharpKarp.lean | tee audit-k.txt
python3 - <<'PY'
from pathlib import Path
import re
out = '\n'.join(Path(p).read_text() for p in ['audit-a.txt','audit-k.txt'])
a = re.findall(r'depends on axioms: \[(.*?)\]', out)
assert len(a) == 12, out
assert all(set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for ax in a), out
PY
leanchecker -v KarpArithmetic
leanchecker -v SharpKarp
python3 -B "$here/check.py"
