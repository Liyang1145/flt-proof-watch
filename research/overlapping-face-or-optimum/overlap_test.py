#!/usr/bin/env python3
"""Check the overlapping-face OR construction over fields of order at most 257.

Python >=3.10, standard library, plus the sibling proof packages' test helpers.
The weighted matrix is built from MLE products, not from the expected counts.
"""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "finite-field-or-optimum"))
sys.path.insert(0, str(here.parent / "sharp-multilinear-or-queries"))
from extension_test import Extension, rank_mod_p
from query_test import all_values, bits, coefficients


def tails(F, n, s):
    """Separate an n-bit tail using a power basis; d=2^s.

    Use z_i = alpha^(2^i), alpha the residue of X. The squarefree monomials
    give distinct powers of degree < d, and the multilinear Lagrange weights
    are a triangular change of basis. Fix any remaining bits to Boolean values.
    """
    t = min(n, s)
    z = tuple(F.p**(1 << i) for i in range(t))
    return [z + bits(j, n-t) for j in range(1 << (n-t))]


def family(F, n, b, r, s):
    """The low-order bits of a vertex are the first query coordinates."""
    a = b+r
    if F.p == 2:  # No midpoint: simply separate the original table.
        return tails(F, n, s)
    half = pow(2, -1, F.p)
    if n < a+s:
        k = min(n, a-1)
        return [(half,)*k + z for z in tails(F, n-k, s)]
    anchor = [(0,)*r + z for z in family(F, n-r, b, r, s)]
    layer = [(half,)*a + z for z in tails(F, n-a, s)]
    return anchor + layer


def certify(F, rows, b, stats):
    """Check the Boolean zero kernel for each matrix, including larger cubes.

    On the all-zero-answer branch remove vertices already forced to zero.
    Compute the exact distribution of weighted sums on the newly seen vertices.
    Only the empty subset may sum to zero. Independently check the rank and
    multiplicities of their distinct coefficients over the prime field.
    """
    N = len(rows[0])
    cap = F.d*(F.p-1)
    live = set(range(N))
    for i, row in enumerate(rows):
        support = {j for j, w in enumerate(row) if w}
        fresh = support & live
        assert len(fresh) == (cap if i else N-(len(rows)-1)*cap)
        reused = len(support)-len(fresh)
        assert reused == (F.d*(1 << b) if i and F.p != 2 else 0)
        stats["overlap_rows"] += bool(reused)
        stats["reused_positions"] += reused
        groups = Counter(row[j] for j in fresh)
        assert max(groups.values()) < F.p
        assert rank_mod_p([F.coords[w] for w in groups], F.p) == len(groups)
        if i:
            assert len(groups) == F.d and set(groups.values()) == {F.p-1}

        ways = {0: 1}
        for j in sorted(fresh):
            new = ways.copy()
            translate = F.add[row[j]]
            for v, count in ways.items():
                y = translate[v]
                new[y] = new.get(y, 0) + count
            stats["subset_dp_transitions"] += len(ways)
            ways = new
        assert ways[0] == 1 and sum(ways.values()) == 1 << len(fresh)
        live -= fresh
    assert not live


def exhaustive(F, rows, stats):
    """Literal weighted answers on every Boolean table, without peeling."""
    tables = 1 << len(rows[0])
    seen = bytearray(tables)
    for row in rows:
        values = all_values(F, row)
        assert values[0] == 0 and values[-1] == 1
        for mask, y in enumerate(values):
            seen[mask] |= (y != 0)
    assert seen == bytearray([0]) + bytearray([1])*(tables-1)
    stats["exhaustive_tables"] += tables
    stats["exhaustive_row_values"] += tables*len(rows)


def six_bit_samples(F, rows, stats):
    """All supports of size 0..3 and their complements, evaluated separately."""
    assert len(rows[0]) == 64
    sparse = [[(j,w) for j,w in enumerate(row) if w] for row in rows]
    for k in range(4):
        for S in combinations(range(64), k):
            hit = complement_hit = False
            for entries in sparse:
                y = z = 0
                for j, w in entries:
                    if j in S:
                        y = F.add[y][w]
                    else:
                        z = F.add[z][w]
                assert F.add[y][z] == 1
                hit |= bool(y)
                complement_hit |= bool(z)
            assert hit == bool(k) and complement_hit
            stats["six_bit_tables"] += 2
            stats["six_bit_row_values"] += 2*len(rows)


def plan(F, n, b, r, s, stats):
    p, d = F.p, F.d
    N, cap = 1 << n, d*(p-1)
    points = family(F, n, b, r, s)
    assert len(points) == len(set(points)) == 1+(N-1)//cap
    assert all(len(z) == n for z in points)
    if n == 0:
        assert points == [()]
    rows = [coefficients(F, z) for z in points]
    stats["matrices"] += 1
    stats["queries"] += len(rows)
    stats["matrix_entries"] += len(rows)*N
    certify(F, rows, b, stats)
    if n <= 4:
        exhaustive(F, rows, stats)
    if n == 6 and p == 7:
        assert (d, len(rows)) in ((1, 11), (2, 6))
        six_bit_samples(F, rows, stats)
    if p != 2 and n >= b+r+s:
        # Without the anchor, p active vertices in one block cancel.
        q = 1 << (n-b-r-s)
        answers = []
        for row in rows:
            y = 0
            for w in row[:p]:
                y = F.add[y][w]
            answers.append(y)
        assert any(answers[:-q]) and not any(answers[-q:])
        stats["omitted_anchor_witnesses"] += 1
    return len(rows)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for these tests.")
    total = Counter()
    for p in range(2, 258):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        a = (p-1).bit_length()
        b = ((p-1) & -(p-1)).bit_length()-1
        r = a-b
        if p-1 != (1 << a)-(1 << b):
            continue
        assert r > 0
        s = 0
        while p**(1 << s) <= 257:
            F = Extension(p, 1 << s)
            stats = Counter(fields=1)
            counts = [plan(F, n, b, r, s, stats) for n in range(9)]
            if p == 7 and F.d == 2:
                assert counts[7] == 11
            print(f"p={p} d={F.d} n=0..8: {counts}", dict(stats), flush=True)
            total.update(stats)
            s += 1
    print("Totals:", dict(total))
    print("PASS")


if __name__ == "__main__":
    main()
