# Optimal one-query OR on sixteen Boolean entries over F₃

The query is any of the 81 points of F₃⁴, and the reply is the multilinear
interpolant of a sixteen-entry Boolean table. A strategy may randomize the
choice of query and the decision after the reply.

- With zero false positives, the best worst-case detection probability is
  **156/433**.
- At false-positive budget e, for 0 ≤ e ≤ 1, the optimal guaranteed
  true-positive probability is **e + (1−e)·156/433**.
- The best two-sided worst-case error is **277/710**.

This is the next cube size after the eight-entry result. It does not follow
by taking the average of the two three-dimensional strategies. An F₃
query with d free coordinates replies 2^d C, where C counts the ones
in the indicated face. Counts divisible by 3 are invisible.

## Exact integer certificates

Give each query of dimension 0 through 4, respectively, 0, 16, 28, 39,
or 236 tickets. Draw one of the 1,732 tickets and accept a nonzero reply.
Each nonzero table is detected by at least 624 tickets.

For the dual, index vertices by binary integers 0–15 and tables by
16-bit masks. Take the orbits of masks 1, 7, 126, and 28665 under
coordinate permutations and bit flips. Give each member of the respective
orbits 78, 13, 19, or 15 tickets. These classes have 16, 96, 32, and 24
members, totaling 3,464 tickets. Every legal query detects at most 1,248
tickets. Thus no distribution on the queries, symmetric or otherwise, beats
624/1732 = 1248/3464 = 156/433. Subtracting each query's accept-on-zero
probability gives the upper bound for arbitrary postprocessing; the bound
is attained by accepting with probability e even on a zero reply.

## Verification

To avoid checking 65,536 tables in Lean, split the cube into two
three-dimensional halves. Transport both halves by the same cube symmetry
until the first is one of 22 representatives. Lean validates the
normalizing paths and invariance, checks all 22×256 representative-half
combinations, and checks the dual against every legal query. The generator
is not trusted: the finite obligations are reduced in the Lean kernel.
The Python checker independently enumerates all nonzero tables, constructs
the dual via all cube symmetries, and checks all 1,296 interpolation
coefficients directly.

Main declarations: `RandomOR4.exact_one_sided`, `RandomOR4.tradeoff`,
and `RandomOR4.optimal_two_sided_error`. Run `bash check-lean.sh` with
Lean and Mathlib on the path (or `lake env bash /path/to/check-lean.sh`
in a matching Lake project), and `python3 check.py` independently.

Tested with Lean 4.31.0 and Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`,
and Lean 4.37.0-rc2 and Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

This is a finite one-query result, not a claim about more queries, a
P versus NP separation, or an official OpenGoat hand-in.
