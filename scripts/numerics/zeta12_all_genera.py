# ZETA12 task 4: Frobenius on the Hodge classes of E_i^a x E_rho^b, exact linear algebra on Lambda^{2k}.
# Asserts the invariant counts over Q, Q(i), Q(sqrt-3), Q(sqrt3), Q(zeta12) against the row formula.
# Model: at an inert prime F(e) = f, F(f) = -p e on each H^1 (a_p = 0); at a split prime F = diag(alpha, conj alpha).
# Run: python3 scripts/numerics/zeta12_all_genera.py
import itertools, sympy as sp
from math import comb
I=sp.I; s3=sp.sqrt(3)
def frob(a,b,p):
    # returns matrix on V = (e_1..e_a, f_1..f_a, e'_1..e'_b, f'_1..f'_b)
    n=2*(a+b); M=sp.zeros(n,n)
    def block(off,m,curve):
        split = (p%4==1) if curve=='i' else (p%3==1)
        if split:
            al={'i':{13:3+2*I,5:1+2*I},'r':{13:(5+3*s3*I)/2,7:(-1+3*s3*I)/2}}[curve][p]
            for j in range(m):
                M[off+j,off+j]=al; M[off+m+j,off+m+j]=sp.conjugate(al)
        else:
            for j in range(m):
                M[off+m+j,off+j]=1      # e_j -> f_j
                M[off+j,off+m+j]=-p     # f_j -> -p e_j
    block(0,a,'i'); block(2*a,b,'r'); return M
def wedge_action(M,k):
    n=M.shape[0]; idx=list(itertools.combinations(range(n),k)); pos={t:i for i,t in enumerate(idx)}
    W=sp.zeros(len(idx),len(idx))
    for j,t in enumerate(idx):
        cols=[M[:,c] for c in t]
        for i,u in enumerate(idx):
            W[i,j]=sp.Matrix([[cols[c][r] for c in range(k)] for r in u]).det()
    return W,idx
def hodge_idx(a,b,idx):
    out=[]
    for i,t in enumerate(idx):
        R=[x for x in t if x<a]; S=[x-a for x in t if a<=x<2*a]
        U=[x for x in t if 2*a<=x<2*a+b]; V=[x for x in t if x>=2*a+b]
        if len(R)==len(S) and len(U)==len(V): out.append(i)
    return out
def inv_dim(a,b,k,primes):
    mats=[]
    for p in primes:
        W,idx=wedge_action(frob(a,b,p),2*k); H=hodge_idx(a,b,idx)
        Wh=W.extract(H,H)
        # Frobenius preserves Hodge span?
        rest=[i for i in range(len(idx)) if i not in H]
        assert W.extract(rest,H).is_zero_matrix
        mats.append(sp.simplify(Wh/p**k)-sp.eye(len(H)))
    A=sp.Matrix.vstack(*mats)
    return len(H)-A.rank(simplify=True), len(H)
fields={'Q':[13,5,7,11],'Qi':[13,5],'Qrho':[13,7],'Qs3':[13,11],'Z12':[13]}
def formula(a,b,k):
    res={}
    for F in fields:
        tot=0
        for r in range(k+1):
            u=k-r; n=comb(a,r); m=comb(b,u)
            A=n*(n+1)//2; B=m*(m+1)//2
            if F=='Q': tot+=A*B
            if F=='Qi': tot+=n*n*B
            if F=='Qrho': tot+=A*m*m
            if F=='Qs3': tot+=(n*n*m*m+n*m)//2
            if F=='Z12': tot+=n*n*m*m
        res[F]=tot
    return res
for (a,b,k) in [(2,0,1),(0,2,1),(1,1,1),(2,2,1),(2,2,2),(3,1,2),(2,1,2),(3,0,2),(1,2,1)]:
    got={F:inv_dim(a,b,k,ps)[0] for F,ps in fields.items()}
    f=formula(a,b,k)
    assert got==f, (a,b,k,got,f)
    print(a,b,k,got,'OK')
