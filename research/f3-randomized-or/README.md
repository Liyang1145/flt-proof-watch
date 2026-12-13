# Exact randomized one-query OR over F₃ on the 3-cube

A Boolean input has eight entries. A query is any point of F₃³ and returns
the unique multilinear extension evaluated there. A one-sided algorithm may
randomize both its single query and how it interprets the reply, but it must
never accept the all-zero input. The largest possible worst-case acceptance
probability on nonzero inputs is **16/33**.

In F₃ a query with coordinate 0 or 1 fixes that bit; a coordinate 2 leaves it
free and gives both bits weight 2. For a face of dimension k containing C
accepted vertices, the reply is therefore 2^k C in F₃. Detection is exactly
the condition 3 does not divide C; in particular a nonempty face can be
invisible.

**Achievability.** Give four tickets to each of the twelve edges, five to
each of the six square faces, and 21 to the whole cube. Draw one of the
99 tickets uniformly, and accept exactly when the reply is nonzero. Every
nonzero table is detected by at least 48 tickets. This is a distribution on
legal interpolation points, not on arbitrary linear tests.

**Optimality.** Use 792 input tickets: 48 per singleton, 12 per three-vertex
path with two cube edges, and 30 per complement of an antipodal pair. The
classes have 8, 24, and 4 members. Every one of the 27 legal queries detects
at most 384 of these tickets. Averaging gives 384/792 = 48/99 = 16/33.
This bounds every query distribution, even asymmetric ones. For any positive
probability query, zero false positives force its conditional acceptance
probability on the zero reply to be zero. Arbitrary randomized postprocessing
therefore cannot do better than accepting all nonzero replies.

Lean checks both finite certificates in the kernel, verifies that the base-2
table and base-3 query encodings are bijective, and proves the minimax result
for probability weights in an arbitrary linearly ordered field, including
real weights. An independent Python checker enumerates all 6,912
table/query combinations (including the zero table) and computes direct
tensor interpolation and both certificates. No numerical optimizer is needed.

- Main theorem: `RandomOR3.exact_one_query`.
- Replay: run `bash check-lean.sh` in **this directory**, using a Mathlib
  environment, e.g. `lake env bash /absolute/path/to/check-lean.sh` from a
  matching Lake workspace. The script resolves its own directory. Tested
  pins: Lean 4.31.0 / Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`;
  Lean 4.37.0-rc2 / Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
- Independent checker: `python3 check.py`.

## Two-sided error

The same certificate proves the full one-query tradeoff. At false-positive
budget e in [0,1], the optimal worst-case true-positive probability is
**e + (1−e)·16/33**. On each query, subtract the acceptance probability on
reply zero and give the remaining mass to the nonzero-reply test. The dual
certificate applies to that remaining mass. To attain the bound, accept
unconditionally with probability e and otherwise use the one-sided strategy.
Balancing the two errors gives optimal worst-case error **17/50**.

Lean theorems: `RandomOR3.tradeoff` and `RandomOR3.optimal_two_sided_error`.
These are finite one-query results, not results for longer adaptive
protocols or P versus NP, and not official OpenGoat submissions.
