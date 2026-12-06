#!/usr/bin/env python3
"""C2d continued: is M itself on a cyclic quotient of F_24 or F_36?

Usage: python zeta12_fermat_quotients_n.py [N]   (N = 24 or 36; any multiple of 12 works;
with no argument both 24 and 36 are run)

Same method as `zeta12_fermat_quotients.py` (exact arithmetic in Z[zeta_N]): list the curves
y^N = x^a (1-x)^b up to isomorphism, the mu_N-invariant triples of characters with M's infinity type
(psi_i at v = 1 mod 4, psi_rho^2 at v = 1 mod 3), and compare the trace of each Galois orbit at the
first eight primes p = 1 mod N with (orbit size / 4) * trace(M).
Result (asserted): for N = 24 and 36 every such orbit has the traces of the piece P of
y^12 = x(1-x)^2 (it is P pulled back along y -> y^2, y^3), and none is M.
"""
import sys
from itertools import combinations
from math import gcd
import numpy as np
if len(sys.argv) < 2:
    import subprocess
    for n in (24, 36):
        subprocess.run([sys.executable, __file__, str(n)], check=True)
    sys.exit(0)
N = int(sys.argv[1])
UN = [v for v in range(1, N) if gcd(v, N) == 1]
def canon(a, b):
    c = (-a-b) % N; best=None
    for t in UN:
        tr=[(t*a)%N,(t*b)%N,(t*c)%N]
        for p in [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]:
            x,y=tr[p[0]],tr[p[1]]
            if x and y:
                k=(x,y); best=k if best is None or k<best else best
    return best
curves=sorted({canon(a,b) for a in range(1,N) for b in range(1,N) if gcd(gcd(N,a),gcd(b,a+b))==1})
def hM(v):  # infinity type of psi_i psi_rho^2 at embedding v (mod 4 / mod 3 patterns)
    return (1 if v%4==1 else 0) + (2 if v%3==1 else 0)
def orbit(hf):
    return {tuple(hf((w*v)%N) for v in UN) for w in UN}
OM = orbit(hM)
cands=[]
for (a,b) in curves:
    c=(-a-b)%N
    U=[u for u in range(1,N) if (u*a)%N and (u*b)%N and (u*c)%N]
    hol={u for u in U if (u*a)%N+(u*b)%N+(u*c)%N==N}
    for T in combinations(U,3):
        if sum(T)%N: continue
        h=tuple(sum(((v*u)%N) in hol for u in T) for v in UN)
        if h in OM: cands.append(((a,b),T))
# group by curve and Galois orbit
seen=set(); orbs=[]
for (ab,T) in cands:
    k=(ab,frozenset(T))
    if k in seen: continue
    o={frozenset((w*u)%N for u in T) for w in UN}
    for x in o: seen.add((ab,x))
    orbs.append((ab,sorted(tuple(sorted(x)) for x in o)))
print(f"N={N}: {len(curves)} curves; invariant orbits with M's infinity type: {len(orbs)}")
# exact trace test at p = 1 mod N using complex-free integer arithmetic in Z[zeta_N] via numpy polys
phi = np.array([int(c) for c in __import__('sympy').Poly(__import__('sympy').cyclotomic_poly(N, __import__('sympy').Symbol('t'))).all_coeffs()[::-1]])
deg=len(phi)-1
def red(v):
    v=list(v)
    for d in range(len(v)-1, deg-1, -1):
        c=v[d]
        if c:
            for j in range(deg+1): v[d-deg+j]-=c*phi[j]
    return np.array(v[:deg]+[0]*max(0,deg-len(v)), dtype=object)[:deg]
def mul(x,y): return red(list(np.convolve(np.array(x,dtype=object),np.array(y,dtype=object))))
Z=[red([0]*k+[1]) for k in range(N)]
def ap_count(p,f):
    sq=[0]*p
    for y in range(p): sq[y*y%p]+=1
    return p-sum(sq[f(x)%p] for x in range(p))
primes=[p for p in range(N+1,1500) if p%N==1 and all(p%d for d in range(2,p))][:8]
for ab,orb in orbs:
    a,b=ab; ok=True; rows=[]
    for p in primes:
        g=next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in range(2,p) if (p-1)%q==0 and all(q%r for r in range(2,q))))
        log=[0]*p; x=1
        for n in range(p-1): log[x]=n; x=x*g%p
        cnt=[0]*N
        for x in range(2,p): cnt[(a*log[x]+b*log[(1-x)%p])%N]+=1
        al={}
        for u in set(sum(orb,())):
            s=np.zeros(deg,dtype=object)
            for j in range(N):
                if cnt[j]: s=s+cnt[j]*Z[(u*j)%N]
            al[u]=-s
        tr=np.zeros(deg,dtype=object)
        for T in orb:
            pr=red([1]); 
            for u in T: pr=mul(pr,al[u])
            tr=tr+pr
        assert all(c==0 for c in tr[1:])
        tM=ap_count(p,lambda x:x**3-x)*(ap_count(p,lambda x:4*x**3+1)**2-2*p)
        rows.append((p,tr[0],tM))
        if tr[0]*4 != len(orb)*tM: ok=False
    print(f"  C^{N}_{ab} orbit size {len(orb)} first triple {orb[0]}: {'= M (x multiplicity)' if ok else 'not M'}  e.g. {rows[:2]}")
    assert not ok and rows[0][0] in (37, 73) and rows[0][1] in (52, -736)   # P's traces, not M's
