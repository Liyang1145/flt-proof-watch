#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
lean --version
lean -DwarningAsError=true -o "$build/RandomOR3.olean" RandomOR3.lean | tee "$build/audit.log"
python3 - "$build/audit.log" <<'PY'
import re
import sys
lines = open(sys.argv[1], encoding="utf-8").read().splitlines()
audits = [re.search(r"depends on axioms: \[(.*?)\]", line) for line in lines]
audits = [m for m in audits if m]
assert len(audits) == 6, lines
for m in audits:
    assert set(m.group(1).split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, m[0]
PY
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
leanchecker -v RandomOR3
python3 check.py
