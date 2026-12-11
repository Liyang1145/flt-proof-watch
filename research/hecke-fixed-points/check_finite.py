"""Exact sanity check for the left-coset convention in the FLT Hecke API."""
e, s, g = (0, 1, 2), (1, 0, 2), (0, 2, 1)
U = V = {e, s}

def mul(a, b):
    return tuple(a[b[i]] for i in range(3))

def inv(a):
    return tuple(a.index(i) for i in range(len(a)))

def act(a, x):
    return tuple(x[inv(a)[i]] for i in range(len(a)))

def reps(h):
    return list({frozenset(mul(mul(u, h), v) for v in V): mul(u, h)
                 for u in sorted(U)}.values())

def hecke(rs, x):
    return tuple(sum(act(r, x)[i] for r in rs) for i in range(3))

R = reps(g)
R2 = [mul(h, s) for h in R]
H = U & {mul(mul(g, v), inv(g)) for v in V}
assert H == {e} and len(R) * len(H) == len(U)
assert hecke(R, (1, 1, 1)) == hecke(R2, (1, 1, 1)) == (2, 2, 2)
assert hecke(R, (1, 1, 2)) == hecke(R2, (1, 1, 2)) == (3, 3, 2)
assert hecke(R, (1, 0, 0)) == (1, 1, 0) and hecke(R2, (1, 0, 0)) == (0, 0, 2)
assert len(reps(e)) == 1 and hecke(reps(e), (1, 1, 2)) == (1, 1, 2)
print("S3: coset count, representative independence, fixed vector, "
      "failure of weaker assumptions, and normalizer checks passed.")

# A case where g moves a, but g·a is U-fixed, with degree two in S4.
def mul4(a, b):
    return tuple(a[b[i]] for i in range(4))

e4, u4, v4, g4 = (0, 1, 2, 3), (3, 1, 2, 0), (1, 0, 2, 3), (0, 1, 3, 2)
a4 = (1, 1, 1, 2)
b4 = act(g4, a4)
assert b4 != a4 and act(u4, b4) == b4 and act(v4, a4) == a4
cosets4 = {frozenset(mul4(mul4(u, g4), v) for v in (e4, v4)): mul4(u, g4)
           for u in (e4, u4)}
assert len(cosets4) == 2
assert tuple(sum(act(q, a4)[i] for q in cosets4.values()) for i in range(4)) == (2, 2, 4, 2)
print("S4: g moves a, U fixes g·a, and a degree-two Hecke operator gives 2(g·a).")
