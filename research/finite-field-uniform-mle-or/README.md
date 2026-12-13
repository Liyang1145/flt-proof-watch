# Uniform multilinear queries over any finite field

Let F have q elements and let f be an n-coordinate truth table with
values in F on the Boolean cube. The oracle returns the canonical
multilinear interpolant on **any** point of F^n.

**Sharp uniform rate.** Every nonzero table has at least (q−1)^n
nonzero replies among the q^n points. A Boolean singleton attains this
minimum. Thus a uniformly sampled query has exact worst-case detection
probability δ = ((q−1)/q)^n, even when inputs are restricted to Boolean
tables. With T independent samples, accepting a nonzero reply gives no
false positives and worst-case failure (1−δ)^T. In particular, Tδ ≥ 2
suffices for failure at most 1/3.

**What changes when inputs can take arbitrary field values.** For a
uniform root vector r, take the table whose extension is
the product of the factors (p_i − r_i). Each table is nonzero and every
fixed query detects exactly a δ fraction of these tables. This proves
that no single randomized query, even with arbitrary zero-false-positive
postprocessing, beats the uniform strategy on **field-valued** inputs.
Using the all-zero-path union bound from PR #16, every finite adaptive
randomized tree with symmetric error ε < 1/2 on field-valued inputs has

```text
T ≥ ((1 − 2ε)/(1 − ε)) / δ.
```

For ε = 1/3 this is Tδ ≥ 1/2, within a factor of four of the stated
sufficient budget before integer rounding. The root witnesses are not
generally Boolean-valued. The upper bound transfers to Boolean tables,
but the matching-rate adversary and unrestricted single-query optimality
do not. In particular this does not contradict the improved nonuniform
Boolean strategies of PRs #14 and #15.

## Proof and replay

The support lower bound splits on a Boolean coordinate, picks a nonzero
half, and uses that each affine line with a nonzero endpoint has at most
one root. Lean checks the coordinate decomposition, interpolation on
Boolean points, tensor root witnesses, weighted minimax, and adaptive
extension. The proofs are generic over finite fields. An independent
script checks all indicated small tables over F₂, F₃, F₄, F₅ and F₇.

The main declarations are `UniformMLE.min_hits`,
`UniformMLE.independent_failure_bound`,
`UniformMLE.one_query_minimax`, and `UniformMLE.field_adaptive_lower`.
Run `lake env bash /path/to/check-lean.sh` in a Mathlib workspace and
`python3 check.py` for the independent check. The release script uses
the `AdaptiveCore.lean` from PR #16 and replays all five new modules.
Tested pins: Lean 4.31.0 / Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`
and Lean 4.37.0-rc2 / Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

This is algebraic-oracle query complexity, not a time bound for ordinary
machines, a P versus NP separation, or an OpenGoat hand-in.
