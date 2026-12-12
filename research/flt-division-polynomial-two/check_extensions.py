"""Independent low-characteristic check; Python 3 standard library only.

Instead of building a Sylvester matrix or taking a gcd, compute the determinant
and nullity of multiplication by g on the four-dimensional algebra K[X]/(f).
"""
from itertools import product


def field(p, modulus):
    """Base-p coefficient vectors in F_p[t]/(modulus); monic, low terms first."""
    n = len(modulus) - 1
    q = p ** n
    elems = range(q)
    vec = [[a // p**i % p for i in range(n)] for a in elems]

    def encode(coeffs):
        return sum(c % p * p**i for i, c in enumerate(coeffs))

    def multiply(a, b):
        tmp = [0] * (2*n-1)
        for i, u in enumerate(vec[a]):
            for j, v in enumerate(vec[b]):
                tmp[i+j] += u*v
        for k in range(2*n-2, n-1, -1):
            for j, c in enumerate(modulus):
                tmp[k-n+j] -= tmp[k]*c
        return encode(tmp[:n])

    add = [[encode(x+y for x, y in zip(vec[a], vec[b])) for b in elems] for a in elems]
    neg = [row.index(0) for row in add]
    mul = [[multiply(a, b) for b in elems] for a in elems]
    # Every nonzero row has a unique 1; failure catches a reducible modulus.
    inv = [None] + [row.index(1) for row in mul[1:]]
    return q, add, neg, mul, inv


def check(p, modulus):
    q, plus, neg, times, inv = field(p, modulus)
    two, four, eight, nine = (i % p for i in (2, 4, 8, 9))
    minus27 = (-27) % p

    def mult_map(f, g):
        # Rows are coefficient vectors of g, Xg, X^2g, X^3g mod f.
        rows = [g]
        for _ in range(3):
            x, y, z, t = rows[-1]
            adjust = times[neg[t]]
            rows.append([adjust[f[0]], plus[x][adjust[f[1]]], plus[y][adjust[f[2]]], z])
        det = 1
        rank = 0
        for j in range(4):
            pivot = next((i for i in range(rank, 4) if rows[i][j]), None)
            if pivot is None:
                continue
            if pivot != rank:
                rows[rank], rows[pivot] = rows[pivot], rows[rank]
                det = neg[det]
            base = rows[rank]
            det = times[det][base[j]]
            scale = times[inv[base[j]]]
            for i in range(rank+1, 4):
                row = rows[i]
                sub = times[neg[scale[row[j]]]]
                for h in range(j, 4):
                    row[h] = plus[row[h]][sub[base[h]]]
            rank += 1
        return (det if rank == 4 else 0), 4-rank

    def add(*terms):
        acc = 0
        for x in terms:
            acc = plus[acc][x]
        return acc

    def mul(*terms):
        acc = 1
        for x in terms:
            acc = times[acc][x]
        return acc

    def evaluate(coeffs, x):
        acc = 0
        for c in reversed(coeffs):
            acc = plus[c][times[acc][x]]
        return acc

    counts = [0]*5
    for a in product(range(q), repeat=5):
        a1, a2, a3, a4, a6 = a
        b = add(mul(a1, a1), mul(four, a2))
        c = add(mul(a1, a3), mul(two, a4))
        d = add(mul(a3, a3), mul(four, a6))
        e = add(mul(a1, a1, a6), mul(four, a2, a6), neg[mul(a1, a3, a4)],
                mul(a2, a3, a3), neg[mul(a4, a4)])
        delta = add(neg[mul(b, b, e)], neg[mul(eight, c, c, c)],
                    mul(minus27, d, d), mul(nine, b, c, d))
        f = [neg[e], neg[mul(two, d)], neg[c], 0, 1]
        g = [d, mul(two, c), b, four]
        det, nullity = mult_map(f, g)
        if p == 2:
            predicted = (mul(a1, a1, a1, a1, evaluate(f, mul(a3, inv[a1]))) if a1
                         else mul(a3, a3, a3, a3))
            expected_nullity = 0 if delta else (2 if a1 else 4)
        else:
            predicted = (neg[mul(b, b, b, evaluate(g, neg[mul(c, inv[b])]))] if b
                         else mul(c, c, c))
            expected_nullity = 0 if delta else (2 if b else 3)
        if det != mul(delta, delta) or predicted != delta or nullity != expected_nullity:
            raise ArithmeticError((q, a, f, g, delta, predicted, det, nullity))
        counts[nullity] += 1
    expected = [q**5-q**4, 0, q**4-q**3, q**3 if p == 3 else 0, q**3 if p == 2 else 0]
    if counts != expected:
        raise ArithmeticError((q, counts, expected))
    print(q, sum(counts), *counts, sep=',')


if __name__ == '__main__':
    print('q,cases,nullity0,nullity1,nullity2,nullity3,nullity4')
    check(2, [1, 1, 1])      # T^2 + T + 1
    check(2, [1, 1, 0, 1])   # T^3 + T + 1
    check(3, [1, 0, 1])      # T^2 + 1
