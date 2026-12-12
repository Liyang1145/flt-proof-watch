# Counting the normalized power-sum derivative solutions

This Lean development formalizes Definition 2.2 and Claim 3.1 in
[Mrinal Kumar and Ben Lee Volk, A Quadratic Lower Bound on Determinantal Complexity](https://arxiv.org/html/2609.34462v1#S3.SS1).
It is a standalone research companion to the
[legacy complexitylib issue #52](https://github.com/SamuelSchlesinger/complexitylib-v1/issues/52);
it is not a change to CSLib Frontier.

Put n = k + 2 and r = n - 1. The formal statement uses the paper's
coordinate order: the first k coordinates are compared with the
normalized next-to-last coordinate, leaving the last free. Formal
differentiation and normalization reduce the first k coordinates to
r-th roots of unity. The final equation is

    z^n = -(1 + sum of the first k coordinates).

There are exactly n distinct last coordinates for each nonzero
right-hand side and exactly one for a zero right-hand side. If Z
counts prefixes with a zero right-hand side, Lean proves the exact
identity

    |S| + r Z = n r^(n-2).

It also proves Claim 3.1, finiteness and at least r^(n-2) solutions,
and the stronger lower bound |S| >= r^r. Deleting one prefix
coordinate bounds Z because the sum determines that coordinate.
For n >= 3, permuting all nontrivial r-th roots produces at least
(n-2)! zero prefixes, giving |S| + r! <= n r^(n-2).
The n=2 and n=3 distinct counts are 2 and 4, kernel-checked.

This formalizes only a counting step of Kumar–Volk's proof, not the
determinantal lower bound. It does not prove, assume, or use a
multihomogeneous Bézout bound. [Sheshadri's separate formalization](https://github.com/karthik202321/power-sum-dc-lean)
takes a different route and counts multiplicities; those are not
the distinct fixed-coordinate solutions counted here.

## Modules and reproduction

- Derivative, Split, CoordinateBridge: exact derivative and coordinate
  reduction; a bijection with dependent coordinate fibers.
- LastRoot, Product, Count: finite fibers and the paper's cardinality
  statement, plus an exact formula.
- CardinalStrength, Vanishing, Sharper: the lower and upper refinements.
- Boundary, Audit: the small exact cases and axiom audit.
- check_counts.py, counts.txt: independent exact arithmetic regression
  for 2 <= n <= 10, using cyclotomic divisibility of integer polynomials.

Use Lean 4.37.0-rc2 and Mathlib at
0c200c9b54fe785fbaeea52be8f47c60245788bc, the pin used by CSLib
Frontier when checked. From a Mathlib environment, put this directory
on LEAN_PATH and run in this directory:

    for f in Derivative Split CoordinateBridge LastRoot Product Count \
             CardinalStrength Vanishing Sharper Boundary Audit; do
      lean -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
    done
    python3 check_counts.py

Audit reports only standard axioms. This is verification of the
standalone modules, not a build of all CSLib Frontier.
