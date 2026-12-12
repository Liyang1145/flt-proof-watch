"""Exact small-n checks using integer cyclotomic divisibility, not numerics."""
from functools import cache
from math import factorial, prod


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide_monic(a, b):
    a, b = trim(list(a)), tuple(b)
    assert b[-1] == 1
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        k, t = len(a) - len(b), a[-1]
        q[k] = t
        for j, v in enumerate(b):
            a[j + k] -= v * t
        trim(a)
    return tuple(q), tuple(a)


@cache
def cyclotomic(m):
    poly = (-1,) + (0,) * (m - 1) + (1,)
    for d in range(1, m):
        if m % d == 0:
            poly, rem = divide_monic(poly, cyclotomic(d))
            assert not rem
    return poly


def weak_compositions(k, m):
    if m == 1:
        yield (k,)
        return
    for z in range(k + 1):
        for tail in weak_compositions(k - z, m - 1):
            yield (z,) + tail


def counts(n):
    k, m = n - 2, n - 1
    zero = total = compositions = 0
    for u in weak_compositions(k, m):
        compositions += 1
        prefix_count = factorial(k) // prod(factorial(t) for t in u)
        total += prefix_count
        if not divide_monic((u[0] + 1,) + u[1:], cyclotomic(m))[1]:
            zero += prefix_count
    assert total == m ** k
    solutions = zero + n * (total - zero)
    assert m ** (k + 1) <= solutions <= n * total
    if k:
        assert solutions + m * factorial(k) <= n * total
    return zero, solutions, compositions


print("n zero-prefixes distinct-solutions compositions")
for n in range(2, 11):
    computed = counts(n)
    print(n, *computed)
assert [counts(n)[1] for n in range(2, 7)] == [2, 4, 30, 284, 3630]
