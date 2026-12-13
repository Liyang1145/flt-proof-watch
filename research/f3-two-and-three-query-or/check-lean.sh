#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
core="${ADAPTIVE_CORE_SOURCE:-$here/../f3-adaptive-tensor-or/AdaptiveCore.lean}"
batch="${BATCH_NORMAL_SOURCE:-$here/../adaptive-or-batch-normal-form}"
small="${RANDOM_OR3_SOURCE:-$here/../f3-randomized-or/RandomOR3.lean}"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
deps=(AdaptiveCore BatchCore BatchFrontier RandomOR3)
new=(HitCode Certificate ExactGeneric Budget2 Budget3Data
     TripleChunk0 TripleChunk1 TripleChunk2 TripleChunk3 TripleChunk4 TripleChunk5
     Budget3 ExactSmall)
cp -- "$core" "$build/AdaptiveCore.lean"
cp -- "$small" "$build/RandomOR3.lean"
cp -- "$batch/BatchCore.lean" "$batch/BatchFrontier.lean" "$build/"
for m in "${new[@]}"; do cp -- "$here/$m.lean" "$build/"; done
cd -- "$build"
lean --version
for m in "${deps[@]}" "${new[@]}"; do
  if [[ "$m" == ExactSmall ]]; then
    lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee axioms.txt
  else
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  fi
done
python3 - <<'PY'
from pathlib import Path
import re
out = Path('axioms.txt').read_text()
deps = re.findall(r'depends on axioms: \[(.*?)\]', out)
assert len(deps) == 13, out
assert all(set(x.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in deps), out
PY
for m in "${new[@]}"; do leanchecker -v "$m"; done
python3 -B "$here/check.py"
