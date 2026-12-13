# Shortest nonempty witnesses for rational register products

For a rational score on words, let (w) be a shortest *nonempty* word of
nonzero score. The residuals obtained by prepending the positive prefixes
of (w) are linearly independent. Evaluate any nonzero finite linear
combination on the suffix completing its longest supported prefix. All
earlier terms evaluate on a shorter nonempty word and vanish; the last
term is a nonzero multiple of the score of (w).

For two linear register machines of dimensions (r,s), the product
residual factors through (rs) coordinates: the pairwise products of
the two intermediate state vectors. Thus a shortest nonempty witness
has length at most (rs). The specialization to the two rank-one update
registers of size (k+1) yields ((k+1)^2), and the existence theorem
requires no promise about the empty-word score. The unary two-cycle and
three-cycle example first succeeds at positive length six and also scores
one at the empty word, attaining the abstract product bound.

- `Prefix.lean`: triangular residual independence.
- `Bound.lean`: explicit bilinear coordinate expansion and rank bound.
- `Registers.lean`: exact linear encoding of the concrete rank-one
  updates and existential bounded witness.
- `Examples.lean`: kernel-checked unary sharpness example.

This is a standalone formalization of a weighted-automata rank argument.
It neither establishes optimality for the restricted update family nor
settles a problem about P versus NP.

## Reproduce

Use either Mathlib commit `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`
(Lean 4.31.0) or `0c200c9b54fe785fbaeea52be8f47c60245788bc`
(Lean 4.37.0-rc2). From this directory, in a shell with that checkout's
Lean executable and dependency paths selected:

```sh
out="$(mktemp -d)"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for mod in Prefix Bound Registers Examples; do
  lean -DwarningAsError=true -DautoImplicit=false -o "$out/$mod.olean" "$mod.lean" || exit
done
for mod in Prefix Bound Registers Examples; do
  leanchecker -v "$mod" || exit
done
```

The axiom audits in the source use only `propext`, `Classical.choice`
and `Quot.sound`; no new axioms or proof placeholders were added.

Run `python3 check.py` for independent integer-score checks of unary
register pairs and cycle products.
