# Exact two- and three-query randomized Boolean OR over F₃³

The input is a Boolean table on the eight vertices of the 3-cube. A query
may be **any** of the 27 points of F₃³ and returns the table's multilinear
extension at that point. The task is to distinguish the all-zero table from
all other tables. Here are the exact values:

| Query budget | Best worst-case hit probability at zero false positives | Best worst-case two-sided error |
| ---: | ---: | ---: |
| 2 | 21/26 | 5/31 |
| 3 | 26/27 | 1/28 |

An explicit finite law over query multisets gives each lower bound on hit
probability simultaneously for all 255 nonzero tables. An explicit
adversarial law over nonzero tables bounds the hit probability of **every**
pair or triple, not just pairs and triples satisfying a symmetry
assumption. Shorter and ordered lists are covered by padding with repeats
and permuting their entries. Each certificate is checked in Lean with
integer weights and no trusted external optimizer.

The [fixed-batch normal form](../adaptive-or-batch-normal-form) then
gives these exact two-sided errors for adaptive query trees, even if only
their all-zero paths are length-bounded. The attaining algorithms respect
the same bound on every transcript. The probability weights in the
optimality statement are finite rational seed laws.

The Lean checker verifies a fast Boolean lookup against the existing
multilinear evaluation theorem and checks the exact integer inequalities.
The independent Python verifier uses direct Lagrange interpolation rather
than the lookup or the generating LP. It covers 378 pairs, 3,654 triples
and 197,763 certificate hit comparisons. The JSON files contain the same
rational primal and dual certificates as the Lean source.

## Verification

- `python3 -B check.py` is a standard-library-only check.
- `bash check-lean.sh` compiles with warnings as errors, audits the
  named theorems, and independently replays each new module. Use Lean
  4.31.0 (Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`) or
  4.37.0-rc2 (Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`)
  and put the pinned dependencies on `LEAN_PATH`.

These are finite oracle-model optima, not general circuit lower bounds
or a P vs NP separation.
