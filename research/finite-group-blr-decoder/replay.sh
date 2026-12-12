#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "Usage: $0 <prepared-checkout-with-pinned-Lake-packages> <Lean-4.37.0-rc2-bin-dir>" >&2
  exit 2
fi
up=$(realpath "$1")
bin=$(realpath "$2")
src=$(dirname "$(realpath "$0")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export PATH="$bin:$PATH"
export LEAN_PATH="$out"
for p in "$up"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$p" ]] && LEAN_PATH="$LEAN_PATH:$p"
done
cd "$src"
lean --version
for mod in BLRBase Pairing Majority Glue Distance Decoder Sharper Boundary Audit; do
  printf '\n=== %s ===\n' "$mod"
  lean -DwarningAsError=true -DautoImplicit=false -o "$out/$mod.olean" "$mod.lean"
done
python3 regression.py
