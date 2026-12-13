#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
run() {
  mod="$1"
  lean --root="$PWD" -j1 -DwarningAsError=true -DautoImplicit=false -o "$out/$mod.olean" "$mod.lean"
}
run AffineBase
for f in AffineShard*.lean; do run "${f%.lean}"; done
run ProofChunks
run AffineFinish
run TightPinned
