# Normal form for randomized OR oracle queries

For deciding whether an oracle is the zero function, adaptive queries give
no better false-positive/false-negative tradeoff than randomized fixed
query lists of the same length. This result allows any positive promise
class, query type and reply type with a distinguished zero and decidable
equality. Probabilities are finite seed laws over an ordered field.

A deterministic tree's path under all-zero answers fixes a query list in
advance. If a real oracle has no nonzero answer in that list, the tree
follows that path exactly. If the tree rejects all-zero answers, replace
it by the rule “accept if this list contains a nonzero answer.” If it
accepts all-zero answers, replace it by immediate acceptance. For each
seed this preserves its answer on the zero oracle and only increases
acceptance on any other oracle; the new number of actual queries is
bounded by the old all-zero path length.

Write α for a false-positive budget, β for a worst-case false-negative
budget, with 0 ≤ α < 1 and β ≥ 0. The following are equivalent:

- a randomized adaptive algorithm with those error budgets and at most
  `T` queries per all-zero path;
- a random list of at most `T` queries with guaranteed nonzero-hit
  probability at least `1 − β/(1 − α)` on the positive promise class.

For the forward implication, condition on the old all-zero run rejecting,
then use its fixed list. The reverse implication mixes immediate acceptance
with probability α and the one-sided batch rule otherwise. Its query limit
holds on every reply transcript. The lists themselves can be issued as
batches; stopping after a hit is just a sequential implementation.

In particular, a symmetric error target ε < 1/2 corresponds to a required
one-sided coverage `(1 − 2ε)/(1 − ε)`. If a worst-case one-sided coverage of
`p` is achieved, the corresponding symmetric error is `(1−p)/(2−p)`; where
`p` is optimal and attained, this also gives the optimal symmetric error.
This makes the fixed-list coverage problem exact at every query budget, not
only for the one-shot examples elsewhere in this repository. It does not
solve that coverage problem for arbitrary families, or separate P from NP.

## Verification

`python3 -B check.py` independently checks all 11,666 depth-at-most-two
trees on two ternary query locations (104,994 tree/oracle pairs), and
4,275 exact rational mixture/oracle cases. `bash check-lean.sh` runs strict
compilation, axiom audit and independent module replay. Use Lean 4.31.0 with
Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`, or Lean 4.37.0-rc2 with
Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`, on `LEAN_PATH`.
