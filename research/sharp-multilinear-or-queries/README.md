# Sharp query complexity for OR on a multilinear extension

An input is a Boolean table on `n` bits: it has `2^n` Boolean entries. A query at a
field point returns the value of the unique multilinear extension of this table.
Over the three-element field, the exact deterministic worst-case number of
queries to tell whether the table is all zero is `2^(n−1)` for `n ≥ 1`.
This includes decision trees whose choice of the next evaluation may depend on
all previous answers. Over a nine-element field the same model instead needs
exactly `2^(n−2)` for `n ≥ 2`.

- **Upper bound:** Pair the vertices that differ only in their first coordinate.
  A query at each pair's midpoint returns half the number of true endpoints.
  Since a positive count is either one or two, its field value is nonzero.
  This construction works over any field with nonzero two, not just the
  three-element field.
- **Lower bound:** For `q` arbitrary linear forms over a prime field of size `p`,
  when `N > q·(p−1)`, apply Chevalley–Warning to the polynomials
  `sum_j a[i,j]·X_j^(p−1)`. Their common zero set cannot consist only of
  the origin. Turning a nonzero solution into its Boolean support yields a
  nonzero table with the same answers as zero. Apply this on the queries made
  on the all-zero branch to handle adaptation.
- **Unrestricted linear queries:** For `N` entries over the prime field, a
  correct detector of budget `q` exists exactly when `N ≤ q·(p−1)`.
  The matching construction counts blocks of size at most `p−1`. Such block
  sums need not be evaluations of the multilinear extension. Over a degree-
  `d` finite extension, unrestricted linear measurements pack `d` prime-field
  coordinates independently, giving `N ≤ q·d·(p−1)`.
- **Why the field size matters:** If a characteristic-three field has an element
  `u` with `u² = −1`, the single point `(u,u)` detects all four two-bit
  entries. Its four weights are `u, 1+u, 1+u, −1` and no nonempty subset sums
  to zero. Every nine-element field has such an element. Fixing all other
  coordinates gives one four-vertex query per suffix; the matching zero-branch
  lower bound counts two prime-field coordinates per answer. The prime-field
  lower bound is not claimed for all characteristic-three fields.
- **Boundary:** A zero-dimensional table has one entry and still needs one query.

## Verification

Tested with Lean 4.31.0 (Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`)
and Lean 4.37.0-rc2 (Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`).
Put the Mathlib build and this directory in `LEAN_PATH`. Compile to `.olean`
files in this order: `PairOR`, `Adaptive`, `PairExtension`, `LinearExtension`,
`AdaptiveExtension`, `Boundary`, `QuadOR`. Compile `Audit.lean` last. The strict
flags are `-DwarningAsError=true -DautoImplicit=false`. Kernel replay also
checks the proof modules on 4.37.

Run `python query_test.py` for exact tests with no third-party dependencies:
truth tables through four variables, small query families, subset-sum
capacity checks, and extension-field witnesses. Counts of evaluated cases
and dynamic-programming transitions are reported separately.

Independent AI-assisted research inspired by OpenGoat task `6d7c91952a7b`.
This is not an official hand-in or an OpenGoat verdict. It is a finite
query-model theorem, not a separation of P and NP.
