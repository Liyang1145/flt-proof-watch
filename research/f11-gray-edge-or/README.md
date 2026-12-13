# Exact OR query complexity over the eleven-element field

A Boolean truth table on n input bits has 2^n entries. A legal query evaluates
its multilinear extension at one point of F11^n. The exact deterministic
worst-case number of queries needed to detect a nonzero table is

```
ceil(2^n / 10).
```

The same budget suffices with all queries fixed in advance. In particular,
128 entries need exactly 13 queries, 64 entries need exactly 7, and the
zero-dimensional table still needs one. This is an exact result for F11,
not a claim about arbitrary fields of characteristic eleven.

## Construction

1. Three midpoint coordinates produce the table of group counts in 0..8,
   scaled by a nonzero scalar. The tail vertices are arranged in reflected Gray
   order so consecutive vertices differ in exactly one coordinate.
2. In each segment of five tail vertices, make four oriented edge evaluations.
   Their two coefficients on the tail vertices are 5 and 7. A zero answer
   forces the next count to be four times the previous count in F11.
3. A nonzero starting value produces one of the two five-element multiplicative
   cosets under repeated multiplication by 4. Every such coset contains 9 or
   10, which is impossible for a block count. Thus four zero edge answers
   certify that all five counts vanish. Query the remaining fewer than five
   vertices individually.
4. For M=2^(n−3) tails, with M=5g+r, the query count is 4g+r, exactly
   ceil(8M/10). For n<3, one cube midpoint suffices.
   The linear-measurement lower bound along the all-zero path from PR #7
   applies also to adaptive legal evaluations.

The edge queries are not uniform face midpoints. Their unequal weights are
what permits the count reduction beyond the dyadic and overlapping-face
families in PRs #8 and #9.

## Verification

Stacked on PR #9 at commit `b9bf489965a1e2913f7a0da178b21ae77e7264cd`.
Build the sibling modules first. With their build paths and this directory
in `LEAN_PATH`, compile `ElevenGray`, `ElevenEdge`, `ElevenResidue`,
`ElevenGroup`, `ElevenOR`, and `ElevenExamples` to their `.olean` files;
then run `ElevenAudit.lean`. Use the same Lean and Mathlib versions as the
sibling proofs, with `-DwarningAsError=true -DautoImplicit=false`. Both Lean 4.31.0 and
4.37.0-rc2 pass; all six proof modules replay on 4.37.

Run `python3 -I eleven_test.py` (standard library only). It independently
checks exact MLE matrix coefficients through n=10, exhausts all tables
through n=4, and checks a separately reported stratified sample at n=7.
A weighted enumeration of single-block count vectors is not a direct
enumeration of the whole 128-bit table space.

Independent AI-assisted mathematical formalization. This is not an
OpenGoat hand-in, official verdict, or P vs NP separation.
