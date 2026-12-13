# Exact multilinear OR-query bounds for primes of the form 2^a + 3

Let p = 2^a + 3 be prime and a ≥ 3. On an n-bit Boolean truth table,
the exact deterministic worst-case query count for OR by evaluating its
multilinear extension over F_p is ceil(2^n / (p−1)). The bound is attained
by a fixed family of legal evaluation points and is unchanged by allowing
adaptivity. The result includes all input dimensions, including zero.

Group 2^a table entries into each midpoint face. The resulting counts
range from 0 to p−3. The only forbidden residues are −1 and −2. They lie
in distinct square cosets: p ≡ 3 (mod 8), so −1 is nonsquare and −2 is
square. A generator of the square subgroup reaches one of those residues
from every nonzero count. In complete Gray-path blocks of (p−1)/2 faces,
one query per edge forces that multiplication when answers vanish. Leftover
faces receive individual queries. Quotient and remainder arithmetic gives
the exact rounded budget, and the Chevalley–Warning lower bound from the
earlier development applies even on an adaptive tree's all-zero path.

Examples: F_19 detects OR on 256 entries in exactly 15 queries; F_67
needs exactly 4 for 256; F_131 needs exactly 4 for 512. The proof also
recovers F_11. Over F_7 the analogous choice of the two forbidden residues
does not hit both square cosets, so this particular construction does not
apply; the separate overlapping-face result is unaffected.

- `Orbit.lean` proves the forbidden-residue orbit property.
- `Edge.lean`, `Block.lean`, and `Tail.lean` implement the field-generic
  oriented edge, quotient/remainder partition, and trivial bounded kernel.
- `Family.lean` proves the matching fixed and adaptive bounds.
- `Examples.lean` gives concrete checks and axiom audits.
- `check.py` implements independent, exact finite regressions.

This is a query-complexity result, not a separation of P from NP and not
an official OpenGoat submission.

## Reproduce

Run `bash check-lean.sh` from a `lake env` shell with either pinned Mathlib
checkout: `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` (Lean 4.31.0) or
`0c200c9b54fe785fbaeea52be8f47c60245788bc` (Lean 4.37.0-rc2).
It compiles the dependency modules from the preceding research directories,
compiles the six new modules, and replays their kernels. A separate
`python3 check.py` currently checks 364,776 orbit residues, 63,948 direct
multilinear weights, and 273,336 Boolean tables. AI assistance was used in
implementation and verification.
