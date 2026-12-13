#!/usr/bin/env python3
"""Independent finite regressions for characteristic-three OR via multilinear queries.

Run: python3 pair_tests.py        (standard library, Python >=3.10)
Separate counts: direct evaluations, enumerated matrices, and compressed DP.
These are finite tests, not substitutes for a proof or an official acceptance.
"""
from collections import Counter
from itertools import product, combinations
from math import prod
from operator import and_
from functools import reduce


class Field:
    """F_p, or F_9 = F_3[u]/(u^2 + 1) with a+b*u encoded by a+3*b."""
    def __init__(self, p, degree=1):
        assert (p, degree) in [(2, 1), (3, 1), (3, 2), (5, 1)]
        self.p, self.d, self.size = p, degree, p**degree
        self.elts = range(self.size)
        def combine(x, y, mul):
            a, b = x % p, x // p
            c, d = y % p, y // p
            real, imag = (a*c-b*d, a*d+b*c) if mul else (a+c, b+d)
            return real % p + p*(imag % p)
        self.add = [[combine(x, y, False) for y in self.elts] for x in self.elts]
        self.mul = [[combine(x, y, True) for y in self.elts] for x in self.elts]
        self.comp = [self.add[x].index(1) for x in self.elts]
        for x in self.elts:
            assert self.add[x][0] == self.mul[x][1] == x
            assert len(set(self.add[x])) == self.size
            if x: assert len(set(self.mul[x])) == self.size
        for x,y,z in product(self.elts, repeat=3):
            a, m = self.add, self.mul
            assert a[x][y] == a[y][x] and m[x][y] == m[y][x]
            assert a[x][a[y][z]] == a[a[x][y]][z]
            assert m[x][m[y][z]] == m[m[x][y]][z]
            assert m[x][a[y][z]] == a[m[x][y]][m[x][z]]
        if degree == 2: assert self.mul[3][3] == 2


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def coefficients(F, q):
    """Literal product over coordinates of each Boolean vertex, bit zero first."""
    row = []
    for x in range(1 << len(q)):
        w = 1
        for i, y in enumerate(q):
            w = F.mul[w][y if x & (1 << i) else F.comp[y]]
        row.append(w)
    return row


def all_values(F, row):
    """Dense linear evaluation on every Boolean table, without using block support."""
    out = [0]
    for weight in row:
        translate = F.add[weight]
        out.extend([translate[v] for v in out])
    return out


def no_zero_sum(F, entries):
    sums = {0}
    for y in entries:
        shifted = {F.add[y][v] for v in sums}
        if 0 in shifted: return False
        sums |= shifted
    return True


def run_plan(F, n, prefix):
    """Test the whole q-family; the n=0 family is the singleton empty tuple."""
    k = len(prefix)
    assert k <= n
    width, N, count = 1 << k, 1 << n, 1 << (n-k)
    tables = 1 << N
    points = [prefix + bits(t, n-k) for t in range(count)]
    assert len(set(points)) == count
    if n == 0: assert points == [()]
    cover = [0] * N
    detects = bytearray(tables)
    for t, q in enumerate(points):
        row = coefficients(F, q)
        idx = [j for j, w in enumerate(row) if w]
        assert idx == list(range(t*width, (t+1)*width))
        for j in idx: cover[j] += 1
        weights = [row[j] for j in idx]
        assert no_zero_sum(F, weights)
        if k == 0:
            assert weights == [1]
        elif prefix == (3, 3) and F.size == 9:
            assert weights == [3, 4, 4, 2]   # u, 1+u, 1+u, -1
        else:
            assert weights == [pow(2, -k, F.p)] * width
        vals = all_values(F, row)
        assert vals[-1] == 1
        block = ((1 << width)-1) << (t*width)
        for A, y in enumerate(vals):
            active = A & block
            assert (y != 0) == bool(active)
            if F.size != 9 or k <= 1:
                assert y == (weights[0]*active.bit_count()) % F.p
            else:
                # Independent arithmetic on real and imaginary coordinates.
                a,b,c,d = bits(active >> (t*width), 4)
                assert y == (b+c-d) % 3 + 3*((a+b+c) % 3)
            detects[A] |= (y != 0)
    assert cover == [1] * N
    assert detects == bytearray([0]) + bytearray([1])*(tables-1)
    lower = (N-1)//(F.d*(F.p-1)) + 1
    assert count >= lower
    assert (count > lower) == (F.size == 9 and k == 1 and n >= 2)
    return tables, tables*count, count*N, count, lower


def check_single_points(F, n):
    """All F^n evaluation points: how large an OR can one row really detect?"""
    N = 1 << n
    free = Counter()
    supports = Counter()
    for q in product(F.elts, repeat=n):
        row = coefficients(F, q)
        nonzero = [w for w in row if w]
        rank = sum(y not in (0,1) for y in q)
        assert len(nonzero) == 1 << rank
        supports[len(nonzero)] += 1
        usable = no_zero_sum(F, nonzero)
        if F.size == 3: assert usable == (rank <= 1)
        if usable:
            assert len(nonzero) <= F.d*(F.p-1)
            free[len(nonzero)] += 1
    assert sum(supports.values()) == F.size**n
    assert max(free) == min(F.d*(F.p-1), N)
    if n == 1:
        assert free[2] == F.size - 2
        midpoints = [x for x in F.elts if F.comp[x] == x]
        assert midpoints == ([] if F.p == 2 else [pow(2,-1,F.p)])
    if F.size == 3:
        assert free[1] == N and free[2] == n*N//2
    return F.size**n, dict(sorted(free.items()))


def check_F3_families(F, n):
    """Enumerate unordered sets of actual F3 MLE queries through the optimum."""
    N = 1 << n
    answer = max(1, N//2)
    failures = []
    for q in product(F.elts, repeat=n):
        vals = all_values(F, coefficients(F, q))
        failures.append(sum(1 << a for a in range(1, len(vals)) if not vals[a]))
    tested = good = 0
    for r in range(answer+1):
        for sub in combinations(failures, r):
            tested += 1
            if not reduce(and_, sub, (1 << (1 << N))-2):
                assert r == answer
                good += 1
    assert good > 0
    return tested, good


def direct_matrices(p, d, N):
    """Exhaust all ordered d-by-N matrices. A nonempty Boolean kernel means failure."""
    nonempty = (1 << (1 << N))-2
    failures = []
    for row in product(range(p), repeat=N):
        vals = [0]
        for y in row: vals += [(v+y) % p for v in vals]
        failures.append(sum(1 << a for a in range(1, len(vals)) if not vals[a]))
    good = tested = 0
    for rows in product(failures, repeat=d):
        tested += 1
        good += (reduce(and_, rows, nonempty) == 0)
    assert tested == p**(N*d)
    return good, tested


def column_dp(p, d):
    """Count all ordered column words over F_p^d by exact subset-sum states.

    A state S includes the empty sum. Appending x is invalid iff -x is already
    reachable. Invalid words enter an absorbing state. Each good word has a
    unique successor for each x. No appeal to a lower bound prunes these states.
    """
    V = list(product(range(p), repeat=d))
    m = len(V)
    index = {v:i for i,v in enumerate(V)}
    shift = [[index[tuple((a+b)%p for a,b in zip(v,w))] for w in V] for v in V]
    neg = [row.index(0) for row in shift]
    states = {1: 1}
    bad = 0
    counts = [1]
    transitions = peak = 0
    while states:
        peak = max(peak, len(states))
        bad *= m
        new = Counter()
        for S, mult in states.items():
            assert S & 1
            src = [j for j in range(m) if S & (1 << j)]
            for x in range(m):
                transitions += 1
                if S & (1 << neg[x]):
                    bad += mult
                else:
                    row = shift[x]
                    T = S
                    for j in src: T |= 1 << row[j]
                    new[T] += mult
        states = new
        good = sum(states.values())
        assert bad + good == m**len(counts)
        counts.append(good)
        assert len(counts) <= m+1  # distinct partial sums give a crude bound
    assert len(counts)-2 == d*(p-1)
    # Explicit unrestricted linear optimum: each coordinate projection repeated p-1 times.
    cols = [index[tuple(int(i==j) for j in range(d))] for i in range(d) for _ in range(p-1)]
    seen = {0}
    for x in cols:
        assert neg[x] not in seen
        seen |= {shift[x][j] for j in seen}
    assert len(seen) == m
    return counts, transitions, peak


def main():
    if not __debug__: raise RuntimeError("Enable Python assertions for these tests.")
    f2, f3, f9, f5 = Field(2), Field(3), Field(3,2), Field(5)
    plans = [('F3-pair',f3,(2,)), ('F9-pair',f9,(2,)), ('F9-quad',f9,(3,3)),
             ('F2-single',f2,()), ('F5-quad',f5,(3,3))]
    for name,F,prefix in plans:
        totals = [0,0,0]
        query_counts, lower_counts = [], []
        for n in range(5):
            pref = prefix[:n]
            if F.size == 9 and n == 1: pref = (2,)
            tables, values, coeffs, q, lb = run_plan(F, n, pref)
            totals = [x+y for x,y in zip(totals,(tables,values,coeffs))]
            query_counts.append(q)
            lower_counts.append(lb)
        print(name, 'n=0..4 tables, row-values, coefficients:', totals,
              'queries:', query_counts, 'linear lower:', lower_counts, flush=True)
    for F in [f2,f3,f5,f9]:
        points = 0
        for n in range(5):
            total, free = check_single_points(F,n)
            points += total
        print('F%d points n=0..4:'%F.size,points,'n=4 usable rows by support:',free,flush=True)
    for n in range(4):
        print('F3 families n=%d tested / optimal:'%n,check_F3_families(f3,n),flush=True)
    matrix_total = transition_total = 0
    for p,d in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2)]:
        counts, transitions, peak = column_dp(p,d)
        transition_total += transitions
        direct = 0
        for N, expected in enumerate(counts):
            if p**(N*d) > 1_100_000: break
            good, tested = direct_matrices(p,d,N)
            assert good == expected
            direct += tested
        matrix_total += direct
        print('F%d^%d'%(p,d),'free counts from N=0:',counts,
              'transitions:',transitions,'peak states:',peak,'direct matrices:',direct,flush=True)
    print('DIRECT MATRICES:',matrix_total,'COMPRESSED GOOD-STATE TRANSITIONS:',transition_total)
    print('PASS')


if __name__ == '__main__':
    main()
