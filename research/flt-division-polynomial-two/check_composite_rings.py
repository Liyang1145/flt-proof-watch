"""Independent evaluation check for the integral doubling certificate."""
from itertools import product
from math import gcd

def verify(modulus):
    evaluations = smooth = 0
    for a1, a2, a3, a4, a6 in product(range(modulus), repeat=5):
        a = a1*a1 + 4*a2
        b = a1*a3 + 2*a4
        c = a3*a3 + 4*a6
        d = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
        assert a*c-b*b == 4*d
        discriminant = -a*a*d - 8*b**3 - 27*c*c + 9*a*b*c
        is_unit = gcd(discriminant, modulus) == 1
        for x in range(modulus):
            f = x**4 - b*x*x - 2*c*x - d
            g = 4*x**3 + a*x*x + 2*b*x + c
            A = a*a - 8*a*x - 32*b - 48*x*x
            B = 12*x**3 - a*x*x - 10*b*x + a*b - 27*c
            assert (A*f + B*g - discriminant) % modulus == 0
            if is_unit:
                assert f % modulus != 0 or g % modulus != 0
                smooth += 1
            evaluations += 1
    return evaluations, smooth

if __name__ == "__main__":
    for m in [2, 3, 4, 5, 8, 9]:
        n,k = verify(m)
        print(f"Z/{m}Z: {n} curves/affine points tested; unit-discriminant cases {k}")
