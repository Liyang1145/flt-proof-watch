# Integral doubling certificates for Weierstrass curves

This independent note addresses **only the degree-two polynomial step**
suggested in [FLT's flatness file](https://github.com/ImperialCollegeLondon/FLT/blob/af239faa138b6486dffc930f6db42eac044fc955/FLT/KnownIn1980s/EllipticCurves/Flat.lean#L224-L242).
It is not a claim on FLT issue #1060, a patch to the upstream project, nor a
proof of finite flatness, unramifiedness, or the general division-polynomial
result. [The existing upstream draft](https://github.com/ImperialCollegeLondon/FLT/pull/1080)
addresses the broader problem.

Put `a=b₂`, `b=b₄`, `c=b₆`, `d=b₈`, so `4d=ac−b²`. The doubling
polynomials are

- `f = X⁴−bX²−2cX−d`;
- `g = 4X³+aX²+2bX+c`.

The integral Bézout identity is

```text
Δ = (a²−8aX−32b−48X²) f + (12X³−aX²−10bX+ab−27c) g .
```

The right side minus `Δ` is
`2(aX+4b+6X²)(4d−ac+b²)` before imposing the invariant relation.
Thus a unit discriminant yields coprimality, with no inversion of 2 or 3.
A common affine zero would force the discriminant to be zero. Nonzero does
not replace unit over a general commutative ring.

In characteristic 2 the degree of `g` can drop. For example
`y²+y=x³` over `F₂` has `f=X⁴`, `g=1`, and `Δ=1`. Use the fixed
degree bounds 4 and 3 for the explicit Sylvester matrix. The Lean proof gives
its determinant as `Δ²` by an integral polynomial identity. It then removes
the padding by monicity of `f` and proves that coprimality is **equivalent**
to the given Weierstrass model having unit discriminant.

## Independent finite checks

- `check_composite_rings.py`: 814,099 curve/point tests over
  Z/mZ for m = 2, 3, 4, 5, 8, 9, including the explicit Bézout certificate.
- `check_double.cpp`: 10,884,850 coefficient tuples across prime fields
  of sizes 2, 3, 5, 7, 11, 13, 17, 19 and 23. Compares the padded
  Sylvester determinant with the squared discriminant and independently
  computes the polynomial gcd. Run `g++ -O3 -std=c++17 check_double.cpp -o /tmp/check-double && /tmp/check-double`.
- `check_extensions.py`: 92,841 tuples in F₄, F₈ and F₉, checked via
  multiplication by `g` in the degree-four quotient algebra, independently
  of the padded Sylvester matrix.

## Lean verification

Use the FLT pin: Lean `v4.36.0-rc2` and Mathlib commit
[`9d581df`](https://github.com/leanprover-community/mathlib4/tree/9d581dfff2e41de989072ea63abf3daf69311520).
After obtaining Mathlib's build cache, run the following from that checkout,
with `proof` set to the absolute path of this directory. The output files
can also be put in a scratch copy of the directory.

```sh
export LEAN_PATH="$proof${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$proof" -DwarningAsError=true -o "$proof/DivisionPolynomialTwo.olean" "$proof/DivisionPolynomialTwo.lean"
lake env lean --root="$proof" -DwarningAsError=true -o "$proof/ResultantTwo.olean" "$proof/ResultantTwo.lean"
lake env lean --root="$proof" -DwarningAsError=true "$proof/Audit.lean"
lake env leanchecker DivisionPolynomialTwo
lake env leanchecker ResultantTwo
```

The audit includes the characteristic-2 degree drop. The six public results
use only `propext`, `Classical.choice` and `Quot.sound`.
