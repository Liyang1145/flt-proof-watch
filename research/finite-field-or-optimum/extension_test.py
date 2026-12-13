#!/usr/bin/env python3
"""Construct optimal OR queries over finite extensions when p-1 is a power of two.

Uses query_test.py from the sibling proof package. Standard library only. Run with assertions enabled.
This finite test of a stronger statement is independent of the formal payload.
"""
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sharp-multilinear-or-queries"))
from query_test import coefficients, all_values


def irreducible(p, d):
    """Trial division through half the degree; low coefficients first."""
    def divides(f, g):
        r = list(f)
        for i in range(len(f)-len(g), -1, -1):
            c = r[i+len(g)-1]
            for j,b in enumerate(g):
                r[i+j] = (r[i+j]-c*b)%p
        return not any(r)
    small = [h+(1,) for k in range(1,d//2+1) for h in product(range(p),repeat=k)]
    for c in product(range(p),repeat=d):
        if c[0] and not any(divides(c+(1,), g) for g in small):
            return c+(1,)
    raise AssertionError('No modulus')


class Extension:
    def __init__(self, p, d):
        self.p, self.d, self.size = p,d,p**d
        self.elts = range(self.size)
        self.mod = irreducible(p,d)
        self.coords = [[(x//p**i)%p for i in range(d)] for x in self.elts]
        def code(v):
            return sum((b%p)*p**i for i,b in enumerate(v))
        def multiply(x,y):
            c = [0]*(2*d-1)
            for i,a in enumerate(self.coords[x]):
                for j,b in enumerate(self.coords[y]):
                    c[i+j] += a*b
            for i in range(d-2,-1,-1):
                for j,b in enumerate(self.mod[:-1]): c[i+j] -= c[i+d]*b
            return code(c[:d])
        self.mul = [[multiply(x,y) for y in self.elts] for x in self.elts]
        self.add = [[code(a+b for a,b in zip(self.coords[x],self.coords[y]))
                     for y in self.elts] for x in self.elts]
        self.neg = [self.add[x].index(0) for x in self.elts]
        self.comp = [self.add[x].index(1) for x in self.elts]
        self.inv = [None]+[row.index(1) for row in self.mul[1:]]
        for x in self.elts:
            assert self.add[x][0] == self.mul[x][1] == x
            assert len(set(self.add[x])) == self.size
            if x: assert len(set(self.mul[x])) == self.size

    def combine(self, c, a):
        """F_p-linear combination of arrays of F_(p^d) scalars."""
        w = [0]*len(a[0])
        for b, row in zip(c,a,strict=True):
            if b:
                mult = self.mul[b]
                w = [self.add[x][mult[y]] for x,y in zip(w,row,strict=True)]
        return w

    def contract(self, a, z):
        left,right = self.mul[self.comp[z]],self.mul[z]
        return [[self.add[left[x]][right[y]] for x,y in zip(v[::2],v[1::2])]
                for v in a]


def rank_mod_p(rows, p):
    basis = {}
    for v in rows:
        for i in range(len(v)):
            x = v[i]
            if not x: continue
            if i not in basis:
                inv = pow(x,-1,p)
                basis[i] = [a*inv%p for a in v]
                break
            v = [(a-x*b)%p for a,b in zip(v,basis[i],strict=True)]
    return len(basis)


def choose_tail(F,W,stats):
    """Choose one evaluation of rank min(d, dim W) on the current kernel."""
    r = min(F.d,len(W))
    vectors = list(product(range(F.p),repeat=r))
    T = W
    tail = []
    while len(T[0])>1:
        forbidden = set()
        for c in vectors[1:]:
            v = F.combine(c,T[:r])
            stats['nonzero_combinations'] += 1
            # Nonzero vector v: one nonzero pair suffices to rule out at most one z.
            i = next(i for i,x in enumerate(v) if x) // 2
            x,y = v[2*i:2*i+2]
            if x != y:
                delta = F.add[x][F.neg[y]]
                bad = F.mul[x][F.inv[delta]]
                assert F.add[F.mul[F.comp[bad]][x]][F.mul[bad][y]] == 0
                forbidden.add(bad)
        assert len(forbidden) <= F.p**r-1 < F.size
        z = next(z for z in F.elts if z not in forbidden)
        T = F.contract(T,z)
        flattened = [[a for u in row for a in F.coords[u]] for row in T[:r]]
        assert rank_mod_p(flattened,F.p) == r
        tail.append(z)
        stats['coordinate_contractions'] += 1
    # The first r images are independent. Express all others in that basis.
    image = {}
    for c in vectors:
        v = F.combine(c,T[:r])[0]
        assert v not in image
        image[v] = c
    new = []
    for w,(v,) in zip(W[r:],T[r:],strict=True):
        combo = F.combine(image[v],W[:r])
        new.append([(x-y)%F.p for x,y in zip(w,combo,strict=True)])
    assert len(new) == len(W)-r
    return tuple(tail),new


def test_plan(F,n,stats):
    p = F.p
    assert (p-1)&(p-2) == 0
    k = min(n,(p-1).bit_length()-1)
    block, M = 1<<k, 1<<(n-k)
    prefix = (pow(2,-1,p),)*k if k else ()
    W = [[int(i==j) for j in range(M)] for i in range(M)]
    queries = []
    matrix = []
    while W:
        tail,W = choose_tail(F,W,stats)
        q = prefix+tail
        assert len(q)==n
        queries.append(q)
        row = coefficients(F,q)
        assert all(len(set(row[i:i+block]))==1 for i in range(0,1<<n,block))
        for j in range(F.d): matrix.append([F.coords[x][j] for x in row[::block]])
        assert rank_mod_p(matrix,p)==M-len(W)
    assert len(queries) == len(set(queries)) == 1+((1<<n)-1)//(F.d*(p-1))
    assert rank_mod_p(matrix,p) == M
    stats['plans'] += 1
    stats['queries'] += len(queries)
    if n<=4:
        tables = 1<<(1<<n)
        seen = bytearray(tables)
        for q in queries:
            for A,y in enumerate(all_values(F,coefficients(F,q))):
                seen[A] |= y!=0
        assert seen==bytearray([0])+bytearray([1])*(tables-1)
        stats['table_checks'] += tables
        stats['row_values'] += tables*len(queries)
    return queries


def main():
    if not __debug__: raise RuntimeError("Enable Python assertions for these tests.")
    stats = dict(plans=0,queries=0,coordinate_contractions=0,nonzero_combinations=0,
                 table_checks=0,row_values=0)
    for p,degrees in [(2,range(1,6)),(3,range(1,6)),(5,range(1,4))]:
        for d in degrees:
            F = Extension(p,d)
            plans = [test_plan(F,n,stats) for n in range(7)]
            print('p,d,modulus:',p,d,F.mod,'queries n=0..6:',list(map(len,plans)),flush=True)
            if p==3 and d==3: print('F27 n=4 example:',plans[4],flush=True)
    print(stats)
    print('PASS')


if __name__=='__main__':
    main()
