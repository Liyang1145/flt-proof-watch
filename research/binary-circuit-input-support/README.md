# Syntactic input support for binary circuits

This independent research note formalizes two properties of the public
OpenGoat binary-circuit model: the exact worst-case size of a syntactic
input cover, and invariance of evaluation under agreement on that cover.
It is not a submission for, or a claim to have answered, an OpenGoat task.

Let a circuit have m gates and R inputs. Retain each in-range input index
mentioned by the output pointer or by either pointer of any gate. This set
is the unique least cover and has size at most min(R, 2m+1). To reach the
bound, let gate j name 2j and 2j+1, and let the output name 2m. This is a
tight bound for **syntax**, not for the number of variables on which the
output function actually depends.

If two length-R inputs agree on the cover, their outputs agree. The proof
maintains agreement on all named wire indices as gates append values.
Equal lengths ensure an absent wire reads the same default on both sides,
including references to future gates or to out-of-range positions.

## Proofs and checks

- `Support.lean`: canonical cover, leastness, cardinality, evaluation invariance.
- `SemanticGeneric.lean`: list-fold agreement used by the evaluation proof.
- `Sharp.lean`: matching lower bound for every pair of parameters.
- `pointers.cpp`, `counts.py`, `results.txt`: executable regression and counts.
- `audit.txt`: Lean axiom audit of the principal declarations.

The three public definition modules come from [open-goat/pequalnp-proofs,
4db4bf95](https://github.com/open-goat/pequalnp-proofs/tree/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs),
in dependency order: CircuitLowerBounds, MetaComplexity, BinaryCircuit.
The verification used Lean 4.37.0-rc2 (97c12b4b) with Mathlib commit
0c200c9b54fe785fbaeea52be8f47c60245788bc. Add these three compiled definition
modules and Mathlib to LEAN_PATH; compile SemanticGeneric.lean to an olean
and include its directory before checking Support.lean and Sharp.lean
with warningAsError. The definition modules are not copied into this repo.

To replay the finite checks from this directory:

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror pointers.cpp -o /tmp/pointer-regression
/tmp/pointer-regression > /tmp/pointer-results.txt
diff -u results.txt /tmp/pointer-results.txt
python3 counts.py
```

The sweep covers 37,788,132 distinct normalized pointer tuples and
285,840,960 deduplicated bit-parallel truth tables. An independent scalar
evaluation checked 48,232,743 ordered input pairs that agree on the
cover in the smaller range. The finite checks supplement the Lean proofs.

AI-assisted formalization; no claim of a new circuit lower bound.
