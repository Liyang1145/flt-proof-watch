# Exponential lower bound for adaptive randomized OR queries over F₃

Given only queries to the multilinear extension of a Boolean truth table
on **4b Boolean coordinates** (2^(4b) entries), decide whether any entry
is one. A query can be any point of F₃^(4b), and the next query can depend
on the previous replies. For a finite randomized query tree with worst-case
error ε < 1/2, the query cap T must satisfy

```text
T ≥ ((1 − 2ε)/(1 − ε)) · (433/156)^b.
```

In fact the cap only has to bound the path when all replies are zero.
At error at most 1/3 and 32 Boolean coordinates the integer lower bound
is **1,762 queries**.

## Proof

1. Use the 168 nonzero Boolean tables in PR #15's dual certificate
   independently in each four-coordinate block. Conjoin the tables across
   blocks. Every such full table is nonzero. The multilinear interpolant
   evaluates to the product of the block interpolants, so any fixed query
   sees a nonzero reply on at most (156/433)^b of the weighted inputs.
2. Fix a random seed and follow its deterministic path on the zero table.
   If this path rejects, the algorithm can accept another input only if a
   query on that path returns something nonzero. A union bound costs at most
   T times the fixed-query bound; it does not assume independence between
   queries or constrain the branches after the first nonzero response.
3. On seeds that accept the zero table, upper-bound acceptance by one.
   If their mass is e, the average acceptance on the nonzero witness tables
   is at most e + (1−e)·T·(156/433)^b. At symmetric error ε, this average
   is at least 1−ε and e≤ε, giving the claimed lower bound.

## Verification

- `TensorOR.interpolation_on_cube` verifies the actual tensor-product
  basis on all Boolean points; `interpolation_tensor` proves factorization.
  Query encodings cover all blockwise field points, not only Boolean points.
- `AdaptiveOR.adaptive_average` is the abstract weighted zero-path bound.
- `TensorOR.exponential_query_lower` and `TensorOR.lower_at_32` are the
  quantitative result and the checked integer example.
- `check-lean.sh` builds the needed #14/#15 modules and all four new
  modules and separately replays the four new modules. Use a matching
  Mathlib workspace, e.g. `lake env bash /path/to/check-lean.sh`.
- `python3 check.py` independently checks 384 full tensor expansions,
  6,561 two-block query caps, and 340,704 adaptive seed/world pairs.

Tested pins: Lean 4.31.0 with Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`,
and Lean 4.37.0-rc2 with Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

This is a lower bound in a specific algebraic oracle model over a fixed
small field, not a matching upper bound, a time lower bound for ordinary
machines, an official OpenGoat hand-in, or a resolution of P versus NP.
