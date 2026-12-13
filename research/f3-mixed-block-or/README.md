# Mixed-block bounds for every number of F₃ Boolean oracle coordinates

The five- and six-coordinate Boolean distributions from
[the orbit certificates](../f3-boolean-orbit-dual) now combine on disjoint
coordinates, with a proof that unused coordinates can be padded away. The
statement is over the ordinary cube on `Fin n`, not only a tensor with a fixed
block size. Each query can be any point of F₃ⁿ.

For every pair of nonnegative integers `a,b` fitting `5a+6b ≤ n`, any finite
adaptive randomized decision tree with rational seed weights, two-sided error
`ε < 1/2`, and at most `T` queries on each all-zero path must satisfy

```
T ≥ ((1−2ε)/(1−ε)) · (8431/2256)^a · (347623/68976)^b.
```

Coordinates outside the blocks multiply the response by 1: the sum of the
two Lagrange coefficients is 1 for every field value. On disjoint blocks the
extension of the product of the input bits is the product of the extensions.
The hard distributions remain supported on nonzero **Boolean** tables.
They can be permuted onto an ordinary `Fin n` coordinate set without changing
the bound.

**Only six candidates are needed** to get the best bound of this form.
Replace each six 5-blocks by five 6-blocks, using exactly the same 30
coordinates and strictly increasing the per-block gain. For each remaining
`a ∈ {0,…,5}` with `5a ≤ n`, fill the most 6-blocks that fit. In particular,
`a=0, b=floor(n/6)` gives a lower bound at every size. At `n=41`, `a=1,b=6`
is best among these mixtures and yields **30,618 queries** at error 1/3; the
better homogeneous padded choice gave 19,024.

This is an oracle query lower bound. It does not claim an optimal randomized
query complexity, a general circuit lower bound, or a P vs NP separation.

## Verification

`python3 -B check.py` uses exact rational arithmetic and direct F₃
interpolation to check 36,022 feasible partitions through size 180 and
19,773 ternary queries of product and padded tables. `bash check-lean.sh`
checks the sources with the pinned Lean/Mathlib library paths on `LEAN_PATH`.
The same pin pairs as the orbit certificates were used: Lean 4.31.0 with
Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`, and Lean 4.37.0-rc2
with Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
