# Stronger adaptive randomized Boolean OR lower bounds over F₃

This refines the four-coordinate dual in [the adaptive tensor proof](../f3-adaptive-tensor-or)
without changing its oracle model. The input is an arbitrary Boolean truth table, queried
through its canonical multilinear extension over **all** of F₃ⁿ. The result is a lower bound,
not an optimal-game value for five or six coordinates, an unrestricted circuit lower bound,
or a P vs NP separation.

For one query, explicit distributions over nonzero Boolean tables give the following upper
bounds on the probability of a nonzero reply:

| Boolean coordinates | Pointwise cap against this distribution | Mixture ticket counts |
|---|---:|---|
| 5 | 2256 / 8431 | 2256, 2820, 1780, 1005, 570 |
| 6 | 68976 / 347623 | 68976, 61968, 160544, 42684, 13451 |

Each mixture component is sampled by applying a uniform coordinate permutation and
independent uniform bit flips to one of five explicit masks. A point in F₃ⁿ fixes coordinates
0 and 1 and leaves coordinates with value 2 free. On its face the multilinear coefficient is
constant and nonzero, so the response is nonzero exactly when the number of selected
vertices is not divisible by 3. The action on points is transitive on each dimension slice.
An exact double count turns five small hit profiles into a cap for **every** point, not merely
an average over independently sampled query points. Lean checks the profile inequalities in
its kernel, without `native_decide`.

On a tensor of `b` blocks, these caps multiply. For a finite randomized query tree with
rational seed weights, two-sided error at most ε < 1/2, and at most `T` queries on each
all-zero transcript, the resulting necessary bounds are

- `T ≥ ((1−2ε)/(1−ε)) · (8431/2256)^b` on `5b` coordinates;
- `T ≥ ((1−2ε)/(1−ε)) · (347623/68976)^b` on `6b` coordinates.

Adaptivity is covered by the all-zero transcript argument: until the first nonzero answer
the algorithm follows a fixed path for each seed. At 36 coordinates and error 1/3, the new
six-coordinate certificate requires at least **8193** queries. The earlier four-coordinate
certificate yielded **4890** at the same size. Both new distributions strictly improve the
four-coordinate rate per coordinate, and the six-coordinate rate strictly improves the
five-coordinate one.

## Verification

Run `python3 -B check.py` (standard library only) for an independent exhaustive check of
the 972 points, all symmetry orbits of the ten base masks, and 1,978,992 distinct
mask/query pairs. With Lean and the pinned Mathlib library paths on `LEAN_PATH`, run
`bash check-lean.sh` for strict compilation, axiom audit and separate kernel replay.

Pinned combinations used here:
- Lean 4.31.0, Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.
- Lean 4.37.0-rc2, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

`OrbitAction`: action, full MLE and covariance. `SliceLaw`: exact averaging and
counting. `OrbitProfiles` plus six `Slice*Part*` modules: finite certificates.
`OrbitDual`: weighted caps. `OrbitTensor`: independent blocks and arbitrary adaptive trees.
`StrongOrbit`: public statements, strict comparisons, grid bijection and numerical bound.
