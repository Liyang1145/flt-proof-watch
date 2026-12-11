# OpenGoat 90836906192d: Edmonds perfect matching on tagged lists

Status: encoding investigated; the polynomial-time machine is **not proved**.
The task asks for one Mathlib TM2 machine and one polynomial valid on all inputs.

Set n = length of the first list, and let L be the length of the tagged input,
so L = n + length of the second list. A candidate involution partitions Fin n
into disjoint two-element cycles. For each two-cycle, the theorem asks for the
bit at i*n+j for the smaller endpoint i and larger endpoint j; this is exactly
the edge condition in the corresponding undirected graph. Conversely, a
perfect matching swaps the two vertices of each edge and yields such an
involution. Missing upper-triangular bits mean false. The first list's values,
matrix diagonal, lower triangle, and trailing bits are ignored. An empty
vertex set accepts; odd n cannot have a fixed-point-free involution.

The checked dependency ab20d5708052 already gives the graph correspondence.
The Python oracle here independently tests it against recursive vertex
pairing. It verifies 33,868 upper-triangle graphs and 631
variable-length adjacency patterns. Neither enumeration proves a polynomial runtime.

The missing witness is a deterministic blossom/augmenting-path solver with a
verified state transition, runtime and exact TM2 encoding. One workable
decomposition is (1) polynomial normalization of the tagged lists, (2) a
bounded augmenting-path primitive, including blossom contraction and lifting,
and (3) a bounded maximum-matching loop. One cannot substitute a solver that
assumes a symmetric, square matrix without proving the normalization bridge.
A machine already certified on the exact tagged word would transfer to the
pair type at zero cost, by reusing the same machine and polynomial. The
registered dependencies examined give general composition and data operations,
not that end-to-end solver.
