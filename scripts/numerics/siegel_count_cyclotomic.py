"""The genus-two count at iI_2 over the cyclotomic fields Q(zeta_12) and Q(zeta_8)  (CS-FRAMES §11.6).

Spectra with D = tr^2 - 4 det = 3 f^2 have F = Q(sqrt 3), K = Q(sqrt 3, i) = Q(zeta_12);
D = 2 f^2 gives K = Q(zeta_8). Here Z[i][E] need not be the maximal order, so the count is stated
through generators: with a, b_E = a/c(a) O_K-ideals as in siegel_count_norms.py and m = e(e+4),

  N(E)/32 = #{ w : (w) = n b_E, n c(n) = (m), w c(w) = m, V(w) in M_2(Z[i]), V(w) = conj(E) mod 2 },

where V(w) = [[x, y], [y, z]] with w = x + y*gamma and beta z = conj(beta) x + (c - a) y.
Asserted for every Hermitian E with D = 3 f^2, t <= 40, and D = 2 f^2, t <= 30, against a direct
count of V (fast_count, using the linear equation for z). Also asserted (Q(zeta_12), p = (1 + i)):
an ideal n prime to p never contributes, and the number of good generators per ideal lies in
{0, 4, 12}. Exact arithmetic; PARI through cypari2.
"""
import sys, math
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'siegel_count_norms.py')).read().split('# (A)')[0]
exec(src)
from collections import Counter, defaultdict
BN=defaultdict(list)
R=200
for x in range(-R,R+1):
    for y in range(-R,R+1):
        n=x*x+y*y
        if n<=R*R: BN[n].append((x,y))
def fast_count(a,b,c,parity):
    # V = [[x,y],[y,z]], E V = V conj(E)  <=>  beta z = conj(beta) x + (c-a) y
    E=[[(a,0),b],[cj(b),(c,0)]]; E4=[[(a+4,0),b],[cj(b),(c+4,0)]]
    T=mm(E,E4); t00,t11,t01=T[0][0][0],T[1][1][0],T[0][1]
    bb=b; nb=b[0]**2+b[1]**2; k=0
    for ny in range(t00+1):
        for y in BN[ny]:
            for x in BN[t00-ny]:
                num=ad(cm(cj(bb),x),((c-a)*y[0],(c-a)*y[1]))
                p=cm(num,cj(bb))
                if p[0]%nb or p[1]%nb: continue
                z=(p[0]//nb,p[1]//nb)
                if y[0]**2+y[1]**2+z[0]**2+z[1]**2!=t11: continue
                if ad(cm(x,cj(y)),cm(y,cj(z)))!=t01: continue
                if parity:
                    Eb=C(E); V=[[x,y],[y,z]]
                    if not all((V[i][j][0]-Eb[i][j][0])%2==0 and (V[i][j][1]-Eb[i][j][1])%2==0 for i in range(2) for j in range(2)): continue
                k+=1
    return k

for (a,b,c) in [(1,(1,0),2),(2,(1,2),3),(2,(2,-1),5),(3,(1,1),5),(4,(2,1),6)]:
    assert fast_count(a,b,c,True)==sym_count(a,b,c,True) and fast_count(a,b,c,False)==sym_count(a,b,c,False)

from fractions import Fraction as Fr
def gens_count(a,b,c):
    t,d=a+c,a*c-(b[0]**2+b[1]**2)
    bnf,pol,I,Ee,sig,mu=field(t,d)
    gam=pari.Mod((Ee-a)/(b[0]-b[1]*I),pol)
    A_=pari.idealadd(bnf,1,pari.lift(gam)); B_=pari.idealdiv(bnf,A_,pari.nfgaloisapply(bnf,sig,A_))
    m=pari.lift(pari.Mod(Ee*(Ee+4),pol)); mI=pari.idealhnf(bnf,m)
    fa=pari.idealfactor(bnf,m); P,ex=fa[0],fa[1]
    fu=[pari.Mod(u,pol) for u in pari('(B)->B.fu')(bnf)]
    tu=pari.Mod(pari('(B)->B.tu')(bnf)[1],pol)
    basis=pari.matconcat([pari.nfalgtobasis(bnf,pari.lift(z)) for z in [pari.Mod(1,pol),pari.Mod(I,pol),pari.Mod(Ee,pol),pari.Mod(I*Ee,pol)]])
    Eb=C([[(a,0),b],[cj(b),(c,0)]]); nb=b[0]**2+b[1]**2
    good=0; ideals=0; per=[]
    for exps in itertools.product(*[range(int(ex[j])+1) for j in range(len(P))]):
        n=pari.idealhnf(bnf,1)
        for j in range(len(P)):
            if exps[j]: n=pari.idealmul(bnf,n,pari.idealpow(bnf,P[j],exps[j]))
        if pari.idealmul(bnf,n,pari.nfgaloisapply(bnf,sig,n))!=mI: continue
        isp=pari.bnfisprincipal(bnf,pari.idealmul(bnf,n,B_),1)
        if any(int(z) for z in isp[0]): continue
        w0=pari.Mod(pari.nfbasistoalg(bnf,isp[1]),pol)
        q=w0*conjK(w0,pol,sig)/pari.Mod(m,pol)
        u0=None
        for es in itertools.product(range(-4,5),repeat=len(fu)):
            u=math.prod([f**e for f,e in zip(fu,es)],start=pari.Mod(1,pol))
            if u*conjK(u,pol,sig)*q==1: u0=u;break
        if u0 is None: continue
        ideals+=1; g0=good
        for k in range(mu):
            w=w0*u0*tu**k
            r=pari.matsolve(basis,pari.nfalgtobasis(bnf,pari.lift(w)))
            r=[Fr(int(pari.numerator(z)),int(pari.denominator(z))) for z in r]
            p=(r[0],r[1]); qq=(r[2],r[3])           # w = p + q e, p,q in Q(i)
            def gm(u,v): return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])
            y=gm(qq,(Fr(b[0]),Fr(-b[1])))           # y = q * conj(beta)
            x=(p[0]+qq[0]*a, p[1]+qq[1]*a)          # x = p + q a
            num=(gm((Fr(b[0]),Fr(-b[1])),x)[0]+(c-a)*y[0], gm((Fr(b[0]),Fr(-b[1])),x)[1]+(c-a)*y[1])
            zz=gm(num,(Fr(b[0]),Fr(-b[1]))); z=(zz[0]/nb,zz[1]/nb)
            ent=[x,y,z]
            if not all(v.denominator==1 for e_ in ent for v in e_): continue
            V=[[tuple(int(v) for v in x),tuple(int(v) for v in y)],[tuple(int(v) for v in y),tuple(int(v) for v in z)]]
            if all((V[i][j][0]-Eb[i][j][0])%2==0 and (V[i][j][1]-Eb[i][j][1])%2==0 for i in range(2) for j in range(2)): good+=1
        P2=[j for j in range(len(P)) if int(P[j][0])==2]
        v2=sum(exps[j] for j in P2)
        WEIGHTS[(v2, good-g0)]+=1
    return good, ideals, mu

from collections import Counter
for FAM, TMAX in ((3, 40), (2, 30)):
    WEIGHTS = Counter(); tested = nz = 0
    for t in range(2, TMAX + 1):
        for f in range(1, t):
            qd = t*t - FAM*f*f
            if qd <= 0 or qd % 4: continue
            d = qd // 4
            for a in range(t + 1):
                if a*(t - a) - d <= 0: continue
                for b in BN[a*(t - a) - d]:
                    g, ni, mu = gens_count(a, b, t - a)
                    assert g == fast_count(a, b, t - a, True), (a, b, t - a)
                    tested += 1; nz += (g > 0)
    if FAM == 3:
        assert all(w == 0 for (v, w) in WEIGHTS if v == 0)
        assert set(w for (v, w) in WEIGHTS) <= {0, 4, 12}
    print(f"D = {FAM} f^2, t <= {TMAX}: generator formula for {tested} energies ({nz} with N > 0); "
          f"(v_2(n), good generators) -> #ideals {sorted(WEIGHTS.items())}")
