"""Verify the characteristic-2 equation identity symbolically and over F4."""
from itertools import product

from sympy import Poly, groebner, symbols

theta, d, x, y, a1, a2, a3, a4, a6 = symbols("theta d x y a1 a2 a3 a4 a6")
variables = (theta, d, x, y, a1, a2, a3, a4, a6)
A = a1 * x + a3
f = x**3 + a2*x**2 + a4*x + a6
f_twist = x**3 + (a2+d*a1**2)*x**2 + a4*x + (a6+d*a3**2)
Y = y + theta*A
relation = theta**2 + theta + d
residual = Y**2 + A*Y + f_twist - (y*y + A*y + f)
basis = groebner([relation], *variables, modulus=2)
assert basis.reduce(residual.expand())[1] == 0
assert Poly(residual - A**2 * relation, *variables, modulus=2).is_zero


def mul(a, b):
    """GF(4), with bit 1 representing the constant and bit 2 theta."""
    p = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return p ^ 7 if p & 4 else p


def curve(c, x, y):
    a1, a2, a3, a4, a6 = c
    x2 = mul(x, x)
    return (mul(y, y) ^ mul(mul(a1, x) ^ a3, y) ^ mul(x, x2)
            ^ mul(a2, x2) ^ mul(a4, x) ^ a6)


checked, original_points, twist_points = 0, 0, 0
for c in product(range(2), repeat=5):
    a1, a2, a3, a4, a6 = c
    twist = (a1, a2 ^ a1, a3, a4, a6 ^ a3)
    for x, y in product(range(4), repeat=2):
        offset = mul(2, mul(a1, x) ^ a3)
        assert curve(c, x, y) == curve(twist, x, y ^ offset)
        assert (y ^ offset) ^ offset == y
        original_points += curve(c, x, y) == 0
        twist_points += curve(twist, x, y ^ offset) == 0
        checked += 1
print(f"Universal polynomial certificate: remainder 0 over GF(2).")
print(f"GF(4): {checked} coefficient/coordinate combinations; "
      f"{original_points} and {twist_points} affine curve points.")
