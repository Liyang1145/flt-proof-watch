"""Exact exhaustive BLR checks. Run with python3 regression.py; no dependencies."""

from itertools import permutations, product
from operator import xor


def check(name, n, add, *, nonabelian=False):
    """Enumerate all functions from the given group table to Z/2."""
    G = range(n)
    table = [[add(x, y) for y in G] for x in G]
    assert all(set(row) == set(G) for row in table)
    assert all(table[x][0] == table[0][x] == x for x in G)
    assert all(table[table[x][y]][z] == table[x][table[y][z]] for x, y, z in product(G, repeat=3))
    assert any(table[x][y] != table[y][x] for x in G for y in G) == nonabelian
    below = corrected = equal = nonadditive = 0
    for f in product((0, 1), repeat=n):
        rejects = sum(f[x] ^ f[y] ^ f[xy] for x, row in enumerate(table)
                      for y, xy in enumerate(row))
        ones = [sum(f[xy] ^ f[y] for y, xy in enumerate(row)) for row in table]
        assert rejects == sum(n - c if fx else c for fx, c in zip(f, ones))
        assert all(c * (n - c) <= rejects for c in ones)
        if 9 * rejects > 2 * n * n:
            continue
        assert all(3 * min(c, n - c) <= n for c in ones)
        g = [int(2 * c > n) for c in ones]
        additive = all(g[table[x][y]] == g[x] ^ g[y] for x in G for y in G)
        if 9 * rejects == 2 * n * n:
            equal += 1
            nonadditive += not additive
            continue
        below += 1
        assert additive and all(3 * min(c, n - c) < n for c in ones)
        distance = sum(fx != gx for fx, gx in zip(f, g))
        corrected += distance > 0
        assert 2 * n * distance < 3 * rejects or distance == rejects == 0
        assert 3 * distance * n <= rejects + 6 * distance**2
        assert 11 * distance < n and 27 * distance * n <= 11 * rejects
    print(f"{name:7} maps={1 << n:5}  below={below:3}  corrected={corrected:3}"
          f"  equality={equal:2}  nonadditive_at_equality={nonadditive:2}")
    return (1 << n), below, corrected, equal, nonadditive


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active.")
    results = [check(f"F2^{k}", 1 << k, xor) for k in range(5)]
    assert tuple(map(sum, zip(*results))) == (65814, 287, 256, 0, 0)
    results.append(check("Z/3", 3, lambda x, y: (x + y) % 3))
    assert results[-1] == (8, 1, 0, 1, 1)
    perms = list(permutations(range(3)))
    results.append(check("S3", 6, lambda x, y: perms.index(tuple(perms[x][i] for i in perms[y])),
                         nonabelian=True))
    # Rotations a and reflections a*r, encoded by a + m*b with b in {0, 1}.
    for m in (4, 6):
        results.append(check(f"D({2*m})", 2*m, lambda x, y: ((x + (-y if x >= m else y)) % m)
                             + m * ((x // m) ^ (y // m)), nonabelian=True))
    totals = tuple(map(sum, zip(*results)))
    assert totals == (70238, 342, 300, 19, 19)
    print("Totals (maps, below, corrected, equality, nonadditive_at_equality):", totals)
