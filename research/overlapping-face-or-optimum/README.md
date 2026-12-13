# Optimal OR queries using overlapping faces

Let K be a field of size p^d, where p is prime and d is a power of two.
Suppose p−1 = 2^a − 2^b with a>b≥0. To detect whether a Boolean table on
n input coordinates is nonzero, the exact deterministic worst-case number
of multilinear-extension evaluations is

```
ceil(2^n / (d · (p−1))).
```

The upper bound is a fixed family of evaluation points. The lower bound
also applies to adaptive algorithms. This covers non-dyadic examples such
as p=7, 13 and 31, includes n=0, and handles characteristic two without
dividing by two. It does not claim the same optimum for all primes or all
extension degrees.

## Construction

Write a=b+r. At a full layer, first restrict the table to the subcube
with the first r coordinates zero and run the smaller detector there.
Each full a-face contains a known b-face anchor. If the earlier answers
are all zero, the anchors contain no accepted entries. The remaining
count in each full face is at most 2^a − 2^b = p−1; thus its count in the
prime field is zero exactly when it is empty. Use the exact recovery
construction from PR #8 to recover this table of counts. The full-face
evaluation identity remains valid even though an unconditioned face can
have more than p−1 entries: only the conditioned count needs to avoid
wraparound.

Since d is a power of two, the recovery queries at each full layer add
an integer 2^(n−a)/d to the smaller ceiling. The residual small cube
requires one legal query. The lower bound follows by considering the
queries made on the all-zero input, as in PR #7.

Lean-checked examples include 11 queries for 64 entries over F7
(the disjoint 16-entry construction uses 12), 11 for 128 entries over
any field of size 49, and 6 for 64 entries over F13.

## Verification

This PR is stacked on PR #8 at commit
`b6f38d8038eab5bec276dac9ee69ecb9cc4fcce2`; it does not edit that PR.
Compile the sibling PR #7 and #8 modules first. Add their build
directories and this directory to `LEAN_PATH`. Compile these modules
to `.olean` in order: `OverlapAnchor`, `OverlapPack`, `OverlapBudget`,
`OverlapFamily`, `OverlapOptimum`, `OverlapExamples`. Compile
`OverlapAudit.lean` last. Strict flags are
`-DwarningAsError=true -DautoImplicit=false`. Use the same pinned
Lean/Mathlib versions as the sibling proofs. Lean 4.31.0 and 4.37.0-rc2
both passed; all six proof modules passed 4.37 kernel replay.

Run `python3 -B overlap_test.py` with the sibling packages present. The
script checks 207 query matrices over 23 fields, exhaustively checks tables
through four coordinates and adds explicit six-coordinate tests over F7 and
F49. The 1,688,702 direct field/table checks do not include the separate
weighted subset-sum certificate transitions.

Independent AI-assisted formalization of an exact query-model bound.
This is not an OpenGoat hand-in, official verdict, or P vs NP separation.
