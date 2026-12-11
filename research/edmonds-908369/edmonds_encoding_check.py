"""Exact finite encoding check; not a polynomial-time matching algorithm."""
from itertools import combinations, permutations
from functools import lru_cache

@lru_cache(None)
def involutions(n):
    return [f for f in permutations(range(n)) if
            all(f[i] != i and f[f[i]] == i for i in range(n))]

def encoded_witness(n, bits):
    return any(all(i >= f[i] or (i*n+f[i] < len(bits) and bits[i*n+f[i]])
                   for i in range(n)) for f in involutions(n))

def has_matching(vertices, edges):
    if not vertices:
        return True
    i, *tail = vertices
    return any((i,j) in edges and has_matching([k for k in tail if k != j], edges)
               for j in tail)

def exercise(n, m, mask, active):
    bits, edges = [True]*m, set()
    for k, (i,j) in enumerate(active):
        bits[i*n+j] = bool(mask >> k & 1)
        if bits[i*n+j]:
            edges.add((i,j))
    actual = encoded_witness(n, bits)
    assert actual == has_matching(list(range(n)), edges)
    assert actual == encoded_witness(n, bits[:n*n] + [False]*max(n*n-m,0))
    return bits, actual

full = short = 0
for n in range(7):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        bits, result = exercise(n, n*n, mask, pairs)
        noisy = [False]*(n*n) + [True,False,True]
        for i,j in pairs:
            noisy[i*n+j] = bits[i*n+j]
        assert result == encoded_witness(n,noisy)
        full += 1
for n in range(5):
    for m in range(n*n+2):
        pairs = [(i,j) for i,j in combinations(range(n),2) if i*n+j < m]
        for mask in range(1 << len(pairs)):
            exercise(n,m,mask,pairs)
            short += 1
assert encoded_witness(2,[False,True]) and not encoded_witness(2,[True])
assert not encoded_witness(2,[False,False,True,False])
assert encoded_witness(0,[True]) and not encoded_witness(1,[True])
print(f"PASS: {full} graph cases and {short} variable-length bit patterns")
