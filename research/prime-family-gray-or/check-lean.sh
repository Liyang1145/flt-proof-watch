#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
run() {
  file="$1"
  name="$(basename "$file" .lean)"
  lean --root="$(dirname "$file")" -DwarningAsError=true -DautoImplicit=false -o "$tmp/$name.olean" "$file"
}
run ../finite-field-or-optimum/FiniteRankTools.lean
for id in PairOR Adaptive LinearExtension AdaptiveExtension; do
  run "../sharp-multilinear-or-queries/$id.lean"
done
run ../finite-field-or-optimum/GreedyOR.lean
run ../overlapping-face-or-optimum/OverlapFamily.lean
run ../f11-gray-edge-or/ElevenGray.lean
for id in Orbit Edge Block Tail Family Examples; do run "$id.lean"; done
for id in Orbit Edge Block Tail Family Examples; do leanchecker -v "$id"; done
