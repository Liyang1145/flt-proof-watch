# Optimal multilinear OR queries over finite field extensions

Fix a finite field K of size p^d, with p prime, and a Boolean truth table on n
input bits. A legal query evaluates its multilinear extension at one point of K^n.
For p−1 a power of two, the exact deterministic worst-case number of queries for
OR, including adaptive algorithms, is

```
ceil(2^n / (d · (p−1))).
```

The same budget suffices nonadaptively. The theorem includes p=2 and n=0.
For example, over a 27-element field, four input bits give 16 table entries
and exactly three queries are necessary and sufficient. For other primes,
the code proves a lower bound and a dyadic construction within a factor of
two, not a general exact formula.

## Proof

- **Recover arbitrary base-field tables.** Under extension degree d, one
  evaluation can be chosen to kill up to d dimensions of the common kernel.
  Take a subspace of dimension at most d and view its nonzero vectors as
  tables over K. There are fewer than |K| such tables. Induction on the
  dimension of the Boolean cube gives a point that is nonzero on each one:
  preserve a nonzero slice of each table, then avoid at most one forbidden
  first coordinate per table. Repeat on the kernel. The unrestricted rank
  lower bound matches this exact recovery construction.
- **Turn recovery into OR.** Use midpoint coordinates to group the Boolean
  entries into blocks of size 2^k < p. A block count cannot vanish modulo p
  unless its block is empty. Evaluate the remaining table of block counts
  by the recovery construction. For a smaller cube use only as many
  midpoint coordinates as the cube has.
- **Rule out faster adaptive trees.** Use the exact linear-measurement
  lower bound from PR #7 along the all-zero transcript. It applies to all
  linear masks, and hence to the smaller class of legal MLE evaluations.

## Verification

This is stacked on PR #7 at commit
`31e36205c655426394cf5bfeee0e4c47bc66710d`; it adds only new files.
Build the sibling `sharp-multilinear-or-queries` proof modules first.
With both directories and the pinned Mathlib build in `LEAN_PATH`,
compile `FiniteRankTools.lean` to its `.olean`, then `GreedyOR.lean`,
then `AuditGreedy.lean`. Both Lean 4.31.0 and 4.37.0-rc2 passed with
`-DwarningAsError=true -DautoImplicit=false`, using the same Mathlib pins
as PR #7. The two new proof modules passed 4.37 kernel replay.

`python extension_test.py` uses only the standard library plus the sibling
query-test script. It checks 91 explicit query plans through six variables,
including a degree-three witness with 65,536 tables, and 855,582 exhaustive
plan-table cases in total.

Independent AI-assisted formalization. This is a query-model result, not
an OpenGoat hand-in, an official verdict, or a P vs NP separation.
