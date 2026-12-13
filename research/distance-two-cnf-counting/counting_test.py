#!/usr/bin/env python3
"""Independent finite checks for the OR-of-CNFs distance-two inequality.

No external packages or Lean files.  Coordinates are numbered from zero.
Bit 2*i+b of B denotes literal (x_i=b); a gate is a frozenset of B;
bit x of S denotes a model.  A tautological clause may have width <= n.

Exhaustive *by reduction*, n<=3: delete redundant gates and clauses while
preserving each live gate's truth set.  The number of gates and the distinct
wide weight can only decrease.  For every independent nonempty S enumerate
each inclusion-minimal cover by nonempty truth sets T subset S.  For each T
enumerate every inclusion-minimal cover of its complement by clause-falsifying
subcubes.  A branch with adequate distinct weight already can be certified
without visiting its completions.  The second bound is checked per clause.
These are exact coverage counts, not counts of individual test executions.
For k=0, D cancels. For positive k, D>=n+1 is trivial. For n>0, k>=n
and D>=2 are trivial; for D=0,1 use |S|<=2^(n-1) by disjoint bit-0 flips.
When n=0, |S|=1 and |C|>=1 suffice.  We also directly test extra scales.

In addition, check all witness-gate maps for two canonical representations
of every nonempty independent subfunction in the small cubes, retaining
overlaps.  The all-subsets maximal forced subcube test for each individual
gate applies to ANY subfamily of models assigned to that gate and any choice
of critical clauses, not just the canonical families.  Larger random cases
use the same exact integer checks and all variable orders.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from random import Random
import argparse
import json

def bits(t):
    while t:
        z = t & -t
        yield z.bit_length() - 1
        t ^= z

def subsets(t):
    z = t
    while True:
        yield z
        if not z:
            return
        z = (z - 1) & t

def independent(s):
    return s and all((x ^ y).bit_count() >= 2 for x,y in combinations(bits(s),2))

def join(ms):
    u = 0
    for m in ms:
        u |= m
    return u

def minimal_covers(S, candidates):
    """Enumerate covers without repeats; candidate = (label, nonempty mask).
    For first uncovered vertex, branch by first remaining candidate covering
    it. Each selected candidate must retain at least one private vertex."""
    def visit(missing, chosen, pool):
        if not missing:
            yield tuple(t for t,_ in chosen)
            return
        v = missing & -missing
        rest = list(pool)
        for a,b in pool:
            if b & v:
                rest.remove((a,b))
                if all(p & ~b for _,p in chosen):
                    old = [(t,p & ~b) for t,p in chosen]
                    yield from visit(missing & ~b, old + [(a,b & missing)], rest)
    yield from visit(S, [], candidates)

class Cube:
    def __init__(self,n):
        self.n = n
        self.N = 1 << n
        self.U = (1 << self.N) - 1
        self.fac = factorial(n)
        self.orders = list(permutations(range(n)))
        self.stats = Counter()
        self.eq = [sum(1 << (2*i + (x>>i & 1)) for i in range(n)) for x in range(self.N)]
        self.no = []
        self.vs = []
        self.weights = []
        self.models_cache = {}
        self.gates = {}
        self.last = {}
        for B in range(1 << (2*n)):
            m = B.bit_count()
            vs = join(1 << (j//2) for j in bits(B))
            bad = sum(1 << x for x,dx in enumerate(self.eq) if not dx & B)
            self.no.append(bad)
            self.vs.append(vs)
            assert bool(bad) == (vs.bit_count() == m)
            if not bad:
                self.stats['tautological_clauses'] += 1
                self.stats['tautological_width_le_n'] += int(m <= n)
            assert bad.bit_count() == (0 if m>vs.bit_count() else 1 << (n-m))
            # All possible critical (x,i) for B, without even restricting x to S.
            pairs = {(y ^ (1<<i),i) for y in bits(bad) for i in bits(vs)}
            direct = {(x,i) for x,dx in enumerate(self.eq) if dx & B
                      for i in range(n) if not self.eq[x ^ (1<<i)] & B}
            assert pairs == direct
            assert len(pairs) == m * bad.bit_count()
            self.stats['distinct_clause_critical_pairs'] += len(pairs)
            self.stats['clauses'] += 1
            wv = []
            for k in range(2*n+3):
                w = ((m - k) << (n - m)) if k < m <= n else 0
                assert w <= (int(m > k) << max(0,n - k - 1))
                wv.append(w)
                self.stats['clause_k_checks'] += 1
            self.weights.append(tuple(wv))
        for d in range(n+3):
            for f in range(n+1):
                assert ((f+1)<<d) <= (1<<f) + (d<<d)
        for v in range(1,self.N):
            for i in bits(v):
                z = sum(1 << j for j,pi in enumerate(self.orders)
                        if next(h for h in reversed(pi) if v>>h&1) == i)
                assert z.bit_count() * v.bit_count() == self.fac
                self.last[v,i] = z
                self.stats['support_coordinate_order_counts'] += 1

    def models(self,A):
        if A not in self.models_cache:
            self.models_cache[A] = self.U ^ join(self.no[B] for B in A)
        return self.models_cache[A]

    def direct(self,S,C,tag):
        n = self.n
        assert independent(S) and join(self.models(A) for A in C)==S
        assert n==0 or S.bit_count() <= 1 << (n-1)
        W0 = frozenset().union(*C)
        s,c = S.bit_count(),len(C)
        for k in range(2*n+3):
            W = {B for B in W0 if B.bit_count() > k}
            w = sum((B.bit_count()-k) * (1<<(n-B.bit_count()))
                    for B in W if B.bit_count() <= n)
            assert w <= len(W) * (1<<max(0,n-(k+1)))
            for d in (*range(n+3), 45):
                lhs = s * (n+k) * (1<<d)
                rhs = k*c*self.N + (s*k*d + w) * (1<<d)
                assert lhs <= rhs, (n,k,S,C,d,w,lhs,rhs)
                self.stats[tag+'_kD'] += 1
        self.stats[tag+'_families'] += 1

    def gate_data(self,A):
        """For every model x of A and order pi, free all coordinates for which
        *some* critical clause has i last. The resulting subcubes are disjoint."""
        if A in self.gates:
            return self.gates[A]
        T = self.models(A)
        assert independent(T)
        n = self.n
        data = {}
        occupied = [0] * self.fac
        for x in bits(T):
            forced = [0] * self.fac
            longest = []
            for i in range(n):
                y = x ^ (1<<i)
                critical = [B for B in A if self.no[B]>>y&1]
                assert critical
                self.stats['gate_model_coordinate_pairs'] += 1
                self.stats['gate_critical_clause_options'] += len(critical)
                choices = 0
                for B in critical:
                    assert B & self.eq[x] == 1 << (2*i + (x>>i & 1))
                    assert B.bit_count()==self.vs[B].bit_count() <= n
                    choices |= self.last[self.vs[B],i]
                for j in bits(choices):
                    forced[j] |= 1 << i
                longest.append(max(critical,key=lambda B:(B.bit_count(),B)))
            count = volume = 0
            for j,F in enumerate(forced):
                subcube = sum(1 << (x^u) for u in subsets(F))
                vol = 1 << F.bit_count()
                assert subcube.bit_count() == vol
                assert not subcube & occupied[j], (n,A,x,self.orders[j],F)
                occupied[j] |= subcube
                count += F.bit_count()
                volume += vol
                self.stats['free_guess_subcubes'] += 1
                self.stats['free_guess_points'] += vol
            data[x] = (count,volume,tuple(longest))
        assert max(u.bit_count() for u in occupied) <= self.N
        self.stats['gate_order_capacity_checks'] += self.fac
        self.stats['gate_syntax_checked'] += 1
        self.gates[A] = data
        return data

    def assignment(self,S,gs,tag):
        """gs specifies exactly one witness gate per increasing model of S.
        Unused gates can only relax the first bound; take C=image(gs)."""
        n,fac = self.n,self.fac
        assert S.bit_count()==len(gs)
        C = frozenset(gs)
        assert independent(S) and join(self.models(A) for A in C)==S
        W0 = frozenset().union(*C)
        charge = Counter()
        total_f = total_vol = 0
        for x,A in zip(bits(S),gs):
            f,vol,longest = self.gate_data(A)[x]
            total_f += f
            total_vol += vol
            charge.update(longest)
        assert total_vol <= len(C) * self.N * fac
        assert sum(charge.values()) == n*len(gs)
        exact_events = 0
        for B,a in charge.items():
            m = B.bit_count()
            assert 0 < m <= n and a <= m*(1<<(n-m))
            exact_events += a * (fac//m)
        # Longest witnesses minimize event count; charging is still by
        # distinct (x,i), never by all satisfying (gate,x,i) triples.
        assert exact_events <= total_f
        s = len(gs)
        for k in range(n+2):
            w = sum(self.weights[B][k] for B in W0)
            assert n*s*fac <= k*exact_events + w*fac
            for d in range(n+2):
                assert ((total_f + s*fac) << d) <= total_vol + ((s*fac*d) << d)
                assert (s*(n+k) << d) <= k*len(C)*self.N + ((s*k*d+w)<<d)
        self.stats[tag+'_assignments'] += 1
        self.stats[tag+'_assigned_pairs'] += n*len(gs)

    def raw(self):
        """All syntactic C for n<=1, all syntactic single gates for n=2."""
        assert self.n<=2
        gates = [frozenset(bits(t)) for t in range(1 << len(self.no))]
        families = ( (gates[i] for i in bits(c)) for c in range(1<<len(gates)) ) if self.n<=1 else ((a,) for a in gates)
        minimal = set()
        for tmp in families:
            C = frozenset(tmp)
            self.stats['raw_candidates'] += 1
            S = join(self.models(A) for A in C)
            if independent(S):
                self.direct(S,C,'raw')
                if self.n==2:
                    A = next(iter(C))
                    if all(self.models(A-{B})!=S for B in A):
                        minimal.add(A)
                    self.gate_data(A)
                if any(not self.no[B] for A in C for B in A):
                    self.stats['raw_with_tautology'] += 1
        return minimal

    def reduced(self):
        """Exact small-cube family coverage with a monotone prefix certificate."""
        n = self.n
        assert n<=3
        raw_min = self.raw() if n<=2 else None
        codes = [s for s in range(1,self.U+1) if independent(s)]
        self.stats['nonempty_codes'] = len(codes)
        mins = {}
        canonical = [{},{}]
        for T in codes:
            blocks = [(B,b) for B,b in enumerate(self.no) if b and not b&T]
            full = frozenset(B for B,_ in blocks if B.bit_count() == n)
            prime = frozenset(B for B,_ in blocks if all(self.no[B ^ (1<<j)]&T for j in bits(B)))
            for rep,A in zip(canonical,(prime,full)):
                assert self.models(A) == T
                rep[T] = A
            ms = [frozenset(c) for c in minimal_covers(self.U^T,blocks)]
            assert len(set(ms))==len(ms)>0
            for A in ms:
                assert self.models(A)==T and all(self.models(A-{B})!=T for B in A)
                self.gate_data(A)
            mins[T] = ms
            self.stats['minimal_gates'] += len(ms)
        if n==2:
            assert raw_min == {A for v in mins.values() for A in v}
        for S in codes:
            ts = [t for t in subsets(S) if t]
            # All functions x |-> T_x with x in T_x subset S; add unused
            # gates freely by monotonicity. Representations may coincide.
            for label,rep in zip(('prime','full'),canonical):
                choices = [[rep[t] for t in ts if t>>x&1] for x in bits(S)]
                for gs in product(*choices):
                    self.assignment(S,gs,label)
            for cover in minimal_covers(S, [(t,t) for t in ts]):
                assert join(cover)==S and all(join(u for u in cover if u!=t)!=S for t in cover)
                s,c = S.bit_count(),len(cover)
                self.stats['minimal_semantic_covers'] += 1
                groups = sorted((mins[t] for t in cover),key=len)
                # For each k, the exact smallest nonnegative w needed across
                # D=0..n; larger D are trivial (k=0 cancels identically).
                need = [max(0,max(s*(n+k-k*d)-((k*c*self.N)>>d)
                                  for d in range(n+1))) for k in range(n+1)]
                def visit(i,seen):
                    self.stats['prefix_nodes_tested'] += 1
                    if all(sum(self.weights[B][k] for B in seen)>=a
                           for k,a in enumerate(need) if a):
                        leaves = prod(len(g) for g in groups[i:])
                        if i < c:
                            self.stats['early_certificates'] += 1
                        else:
                            self.stats['complete_tuples_tested'] += 1
                        return leaves
                    assert i < c, (n,S,cover,seen,need)
                    return sum(visit(i+1,seen|A) for A in groups[i])
                count = visit(0,frozenset())
                assert count == prod(len(g) for g in groups)
                self.stats['minimal_syntax_covered'] += count
        assert self.stats['minimal_syntax_covered'] == [1,2,50,2919996670][n]

    def parity(self):
        n = self.n
        S = sum(1<<x for x in range(self.N) if x.bit_count()%2==0)
        A = frozenset(B for B,b in enumerate(self.no) if b and not b&S and B.bit_count()==n)
        self.direct(S,{A},'parity')
        self.assignment(S,[A]*S.bit_count(),'parity')
        if n:
            # For n>=2 choose k=n-2 or n-1: at D=0,1 both bounds tight.
            for k in range(max(0,n-2), n):
                w = sum(self.weights[B][k] for B in A)
                assert w == len(A) << max(n-k-1,0)
                for d in (0,1):
                    assert S.bit_count()*(n+k)*(1<<d) == k*self.N + ((S.bit_count()*k*d+w)<<d)
            if n==3:
                A2 = A | {3}
                assert self.models(A2)==S
                C = {A,A2}
                self.direct(S,C,'overlap')
                for gs in product(C,repeat=S.bit_count()):
                    self.assignment(S,gs,'overlap')
                for B in A:
                    triples=[(g,x,i) for g in C if B in g for x in bits(S) for i in range(n)
                             if (self.no[B]>>(x^(1<<i)))&1]
                    assert len(triples)==6 and len({(x,i) for _,x,i in triples})==3

    def random_cases(self,rng,runs):
        n = self.n
        if not n:
            return
        for rep in range(runs):
            xs = list(range(self.N))
            rng.shuffle(xs)
            goal = rng.randint(1,min(self.N//2,12))
            S = 0
            for x in xs:
                if independent(S | (1<<x)):
                    S |= 1<<x
                    if S.bit_count()>=goal:
                        break
            ts = [0]*rng.randint(1,min(6,S.bit_count()+2))
            for x in bits(S):
                ts[rng.randrange(len(ts))] |= 1<<x
                for j in range(len(ts)):
                    if rng.randrange(4)==0:
                        ts[j] |= 1<<x
            # For a target T, start with all single-point blockers then
            # randomly delete literals while maintaining T satisfiability.
            C = set()
            for T in ts:
                A = set()
                bad = self.U ^ T
                while bad:
                    y = rng.choice(list(bits(bad)))
                    B = ((1<<(2*n))-1) ^ self.eq[y]
                    order = list(bits(B))
                    rng.shuffle(order)
                    for j in order:
                        if rng.randrange(4) and not self.no[B^(1<<j)]&T:
                            B ^= 1<<j
                    bad &= ~self.no[B]
                    A.add(B)
                for _ in range(rng.randrange(6)):
                    B = rng.randrange(len(self.no))
                    if not self.no[B]&T:
                        A.add(B)
                if rep%3 == 0:
                    A.update((3,len(self.no)-1))
                assert self.models(frozenset(A)) == T
                C.add(frozenset(A))
            self.direct(S,C,'random')
            choices = [[A for A in sorted(C,key=lambda g:sorted(g)) if self.models(A)>>x&1] for x in bits(S)]
            if prod(map(len,choices)) <= 32:
                samples = product(*choices)
            else:
                samples = {tuple(v[0] for v in choices),tuple(v[-1] for v in choices)}
                samples.update(tuple(rng.choice(v) for v in choices) for _ in range(8))
            for gs in samples:
                self.assignment(S,gs,'random')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int,default=314159265)
    parser.add_argument('--max-n', type=int,choices=range(7),default=6)
    parser.add_argument('--random', type=int,default=120, help='number of families per positive dimension')
    opts = parser.parse_args()
    if not __debug__:
        raise RuntimeError('run without -O: assertions are the tests')
    rng = Random(opts.seed)
    total = Counter()
    print(json.dumps(vars(opts),sort_keys=True),flush=True)
    for n in range(opts.max_n+1):
        cube = Cube(n)
        if n<=3:
            cube.reduced()
        cube.parity()
        cube.random_cases(rng,opts.random)
        print(json.dumps({'n':n,**cube.stats},sort_keys=True),flush=True)
        total.update(cube.stats)
    print(json.dumps({'total':dict(sorted(total.items()))}),flush=True)
    print('PASS',flush=True)
if __name__ == '__main__':
    main()
