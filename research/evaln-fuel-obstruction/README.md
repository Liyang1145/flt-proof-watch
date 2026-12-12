# A numerical-fuel obstruction for bounded Machine → Code simulation

For Mathlib's `Nat.Partrec.Code.evaln`, an input accepted at fuel `k`
is a natural number strictly less than `k`. This is a guard on the
**value** of the encoded input, not its bit length.

* `EvalnFuel.lean`: an injectively encoded finite domain on which all
  runs return a value at the same fuel has cardinality at most that
  fuel. For all `n`-bit words the lower bound is `2^n`.
* `PolynomialFuel.lean`: for sufficiently large lengths, any code and
  any injective encoding have a word that fails for **every** fuel
  bounded by `C * (n + 1)^d`.
* `BridgeFuel.lean`: applies the finite-domain result to PleaNP's
  existing `MachineCodeBridge.simulates`. It gives a concrete
  counterexample to that same-fuel bridge even with injective inputs
  and a one-step machine that never calls its oracle. Two one-bit
  words already force fuel at least two, irrespective of decoding.
* `UBBridge.lean`: the same obstruction holds for PleaNP’s actual
  `ubM` verifier on the four genuine certificates at unary parameter
  2. Both oracle answers halt in two transitions. This concerns the
  verifier, not a decider for the unary language.
* `Rank.lean`, `Exhaustive.lean`: exact dense and sparse encoding
  thresholds for zero and identity, and a colliding encoding that
  succeeds at fuel one. The executable test exercises both codes on
  511 words of lengths 0–8 and makes 1,051,638 evaluator comparisons.
* `Audit.lean`: displays axiom dependencies of the main results.

## Scope

This is independent of the different-output collision discussed in
[PleaNP #230](https://github.com/philipdallen/PleaNP/issues/230).
It neither rules out unbounded simulation nor gives a Turing-machine
runtime lower bound, a lower bound for all evaluation models, or a
P vs NP separation. A replacement cost-preservation interface would
need a different evaluator or a budget allowed to depend on the
numeric input; neither fix is claimed here.

The one-step result uses PleaNP's public `BridgeSpec.lean` (blob
`35643613e48c95e0db3b88d31e7c7540e59cb087`) and `Oracle.lean`.
Lean is pinned to 4.31.0; Mathlib is the PleaNP pin
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

## Verification and reproduction

The local kernel check used the exact pinned declarations with the
umbrella imports in scratch copies of `BridgeSpec.lean` and
`BGSDiagonal.lean` narrowed to the specific Mathlib modules they use;
the declarations were unchanged. `DiagonalUB.lean` was unmodified.
No modification to the upstream project is required.

From a PleaNP checkout at `cbf43f479c73019af327a6f7d44c7861ef8e2834` with its pinned dependencies,
run `lake build PleaNP.Barriers.BridgeSpec PleaNP.Barriers.DiagonalUB` in `lean/`. Set `p` to
the absolute path of this directory in the research repository, then
run from PleaNP's `lean/` directory:

```bash
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in EvalnFuel PolynomialFuel BridgeFuel UBBridge Rank; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
  lean -DwarningAsError=true Audit.lean
  lean -DwarningAsError=true Exhaustive.lean
' bash "$p"
```
