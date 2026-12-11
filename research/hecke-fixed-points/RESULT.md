# Evaluating the abstract Hecke operator on a fixed translate

This is an independent proposal for the Imperial College London FLT project's
abstract Hecke operator API. It does not resolve the assigned commutativity
issues and has not been submitted upstream.

Let `G` act on the additive module `A`. Given `U,V ≤ G`, `g ∈ G`
and `a ∈ A^V`, set `S = {ugV : u ∈ U}`. Suppose that `S` is finite
and `g·a` is `U`-fixed. Every representative of a class in `S` has form
`ugv`. Since `v·a=a` and `u·(g·a)=g·a`, each summand equals
`g·a`. Thus the abstract Hecke operator satisfies
`T_g(a) = |S| · (g·a)`, with natural-number repeated addition in `A`.
If `g` and `U` both fix `a`, this specializes to `T_g(a)=|S|·a`.
In particular the scalar formula holds for a globally fixed vector.

For orientation, `u₁gV=u₂gV` iff `u₂⁻¹u₁ ∈ U ∩ gVg⁻¹`. The Lean
statement uses `h.toFinset.card`, so it does not require a separate
group-index identity or any normality assumptions.

## Verification

* `python3 check_finite.py` checks both the result and its limits in finite
  permutation actions. In the S₃ example, simply assuming V-fixedness
  does not give the scalar formula. In the S₄ example, g moves the input,
  but the Hecke operator still gives twice its translate.
* Apply `fixed-points.patch` to upstream commit
  `9b206551518fab091d7c5170fece4e0f414646cc`, then run the following under
  the pinned Lean toolchain. The exact module built successfully using
  the original imports. Both new lemmas depend only on
  `[propext, Classical.choice, Quot.sound]`, not on `sorryAx`.
  The full FLT suite was not run.

```sh
lake build +FLT.AutomorphicForm.QuaternionAlgebra.HeckeOperators.Abstract
lake env lean /path/to/CheckHeckeAxioms.lean
```
