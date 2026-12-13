# Integer-scale OR-of-CNFs counting for distance-two codes

Let `S` be a binary code in `{0,1}^n` whose distinct points differ in at least two
coordinates. Let `C` be a set of CNF gates whose disjunction recognizes `S` exactly.
Let `W` consist of the distinct clauses of width `m > k` appearing in the gates, and
let `w` sum `(m−k)·2^(n−m)` over the clauses in `W` with `m ≤ n`.
For every nonnegative integer `D`, the Lean theorem proves:

- `|S|·(n+k)·2^D ≤ k·|C|·2^n + (|S|·k·D+w)·2^D`
- `w ≤ |W|·2^(n−(k+1))`

All exponents use natural-number subtraction. Neither nonemptiness of `S` nor
`k > 0` is needed. Clauses can include both literals of one variable; such a clause cannot be
critical. No restriction on overlap between gates is imposed.

## Proof

1. Assign each accepted word to one accepting gate and select a critical clause for
   every bit. A single flip leaves the code, so some clause of that gate fails.
2. Under a fixed variable order, call a bit forced when it is last in its critical
   clause. The corresponding free-guess subcubes for distinct words assigned to
   the same gate are disjoint: the earliest disagreement is not forced in either
   word. Counting these subcubes gives the exact `|C| · 2^n` budget.
3. A bit is last in exactly the fraction `1/m` of orders. A width-`m` clause can
   serve at most `m · 2^(n-m)` critical pairs across all gates; assignments are
   counted once, not once per accepting gate. Sum the weighted deficiencies
   after clearing the denominators. A separate theorem gives the exact number of
   critical pairs of any single clause: full capacity when each variable has one
   sign, and zero otherwise.
4. The integer supporting inequality
   `(F+1)·2^D ≤ 2^F+D·2^D` yields the scale bound. The upper bound on
   `w` follows from `m-k ≤ 2^(m-k-1)` for `m>k`.

`ParitySharpness.lean` checks every premise for the three-bit even-parity code
recognized by one gate. With `k=1`, there are four width-three clauses and `w=8`;
both bounds are exact, the scale bound at `D=0` and `D=1`.

## Verification and scope

On Lean 4.31.0 (Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`) and
Lean 4.37.0-rc2 (Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`), compile
`DistanceTwoCNFCounting.lean` and `ParitySharpness.lean` with
`lean -DwarningAsError=true -DautoImplicit=false`.
To run the audit, first emit both `.olean` files and make their directory
visible in `LEAN_PATH`, then compile `Audit.lean`. The 4.37 kernel replay checks both modules.
The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The two Python scripts run without third-party dependencies.
`python critical_clause_test.py` exhausts all clauses through 10 variables;
`python counting_test.py` checks small exact gate families, a monotone-pruned
exhaustive coverage of minimal representations through 3 variables, and
seeded larger samples. The scripts distinguish visited cases from those covered
by pruning.

Independent formalization inspired by OpenGoat task `cb4d3eb86fe9`; this is
a research PR, not an OpenGoat hand-in, official verdict, or P vs NP separation.
The proof and test files were developed with AI assistance.
