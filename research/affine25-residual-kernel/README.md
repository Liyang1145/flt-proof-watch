# Exact residual-area bound for an affine-plane cover component

This certificate concerns the fixed order-five, 25-by-30 incidence table in
OpenGoat task `b14524cda0e840da77b8613a7972d3fa6a5b75fc1c2bde7b1f097b02a1e6b646`
(statement credited to TheLarkInn). After the specified two covered
rectangles are removed, each eligible residual rectangle has at most 52
cells. For each of the six choices of the second rectangle, an eligible
configuration attains 52.

The certificate does not decide whether 13 rectangles cover the plane. This
standalone repository contribution is separate from an OpenGoat submission.

## Proof structure

- `AffineBase.lean` bridges the bit masks to the original Finsets and proves
  soundness of cardinality-based branch pruning. A sorted list of per-row
  intersection counts gives a bound for every possible remaining column
  cardinality.
- The 28 `AffineShard*.lean` modules discharge the finite Boolean checks
  with kernel evaluation, not native-evaluation axioms.
- `ProofChunks.lean` joins the search partitions and `AffineFinish.lean`
  transfers the result to the exact statement. `TightPinned.lean` checks all
  six equality witnesses.
- Independently, `exhaust.cpp` directly checks the 8,388,608 candidate row
  sets. Of those, 7,340,032 satisfy the additional constraint, giving
  44,040,192 checked residual bounds across the six cases.

## Reproduce

Use Lean 4.31.0 and Mathlib commit
`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Select that checkout's
dependencies in a `lake env` shell, then run `bash check-lean.sh` from this
directory. The final command audits the exact theorem's axioms. For the
independent checks, build `c++ -std=c++20 -O3 exhaust.cpp -o /tmp/affine25`
and run `/tmp/affine25`.

AI assistance was used in implementation and verification.
