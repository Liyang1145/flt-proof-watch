#!/usr/bin/env python3
"""Produce diagnostic certificates, all verified by Lean independently of this generator."""
from itertools import permutations,product
from collections import deque
from pathlib import Path

def trits(i): return [(i//(3**a))%3 for a in range(3)]
def tcode(w): return sum(a*3**i for i,a in enumerate(w))
def swap(v,i,j): w=list(v);w[i],w[j]=w[j],w[i];return w
vs=[[(x^1) for x in range(8)],[(x^2) for x in range(8)],[(x^4) for x in range(8)]]
vs += [[sum(a*2**j for j,a in enumerate(swap([(x>>i)&1 for i in range(3)],k,k+1))) for x in range(8)] for k in range(2)]
qs=[[tcode([1-a if j==k and a<2 else a for j,a in enumerate(trits(x))]) for x in range(27)] for k in range(3)]
qs += [[tcode(swap(trits(x),k,k+1)) for x in range(27)] for k in range(2)]
faces=[sum(1<<x for x in range(8) if all(a==2 or a==x>>i&1 for i,a in enumerate(trits(q)))) for q in range(27)]
def twist(f,g): return sum(1<<v for v in range(8) if f>>vs[g][v]&1)
paths, reps = {},[]
for f in range(256):
    if f in paths:continue
    reps.append(f); paths[f]=[]
    pending=deque([f])
    while pending:
        u=pending.popleft()
        for g in range(5):
            v=twist(u,g)
            if v not in paths:paths[v]=[g]+paths[u];pending.append(v)
dx=[]
spec=[(1,78),(7,13),(126,19),(28665,15)]
for f,w in spec:
    active=[i for i in range(16) if f>>i&1]
    o=sorted({sum(1<<(sum((i>>k&1)<<j for j,k in enumerate(p))^t) for i in active)
              for p in permutations(range(4)) for t in range(16)})
    dx.extend((v%256,v//256,w) for v in o)
assert len(dx)==168
header='''import RandomOR3

set_option autoImplicit false
open scoped BigOperators

namespace RandomOR4
abbrev Half := RandomOR3.Table
abbrev Q3 := RandomOR3.Query
abbrev V3 := RandomOR3.Vertex
abbrev Table := Half × Half
abbrev Query := Q3 × Fin 3
abbrev Sym := Fin 5
'''
def lean(xs): return '['+', '.join(lean(x) if isinstance(x,list) else str(x) for x in xs)+']'
def lines(xs,fmt,per): return '[\n'+',\n'.join('  '+', '.join(fmt(x) for x in xs[i:i+per]) for i in range(0,len(xs),per))+']'
p=header+f'''
/-- Vertex permutations: the three bit flips and the two adjacent bit swaps. -/
def vertexPerms : List (List V3) := {lean(vs)}

def queryPerms : List (List Q3) := {lines(qs,lean,1)}

def vertexPerm (g : Sym) (x : V3) : V3 := ((vertexPerms.getD g.val []).getD x.val 0)

def queryPerm (g : Sym) (q : Q3) : Q3 := ((queryPerms.getD g.val []).getD q.val 0)

def masks : List Nat := {lean(faces)}

def faceMask (q : Q3) : Nat := masks.getD q.val 0

def halfReps : List Half := {lean(reps)}

def normalizePaths : List (List Sym) := {lines([paths[f] for f in range(256)],lean,10)}

def witnesses : List (Table × Nat) := {lines(dx,lambda r:f"(({r[0]}, {r[1]}), {r[2]})",6)}
end RandomOR4
'''
Path('Data4.lean').write_text(p)
# The generated shard declarations are independent of all unverified generators.
chunks=[reps[i:i+4] for i in range(0,len(reps),4)]
for j,rs in enumerate(chunks):
    code='import Core4\n\nset_option autoImplicit false\nopen scoped BigOperators\nnamespace RandomOR4\n\n'
    for r in rs:
        code+=f'''set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
theorem score_{r} : ∀ b : Half, ({r} : Half) ≠ 0 ∨ b ≠ 0 → 624 ≤ pairScore {r} b := by
  decide +kernel

'''
    Path(f'Cases4_{j}.lean').write_text(code+'end RandomOR4\n')
Path('reps.txt').write_text(' '.join(map(str,reps)))
print(reps, len(dx))
