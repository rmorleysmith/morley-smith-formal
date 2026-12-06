from fractions import Fraction as F
from math import comb
# P = list p[j] = coeff of X^j Y^(w-j)
def polymul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def polypow(a,n):
    r=[F(1)]
    for _ in range(n): r=polymul(r,a)
    return r
def act(P,M,w):
    (a,b),(c,d)=M
    # X -> aX+bY, Y -> cX+dY ; linear form as [coeff of Y, coeff of X] indexed by X-degree
    LX=[F(b),F(a)]; LY=[F(d),F(c)]
    r=[F(0)]*(w+1)
    for j,p in enumerate(P):
        if p==0: continue
        t=polymul(polypow(LX,j),polypow(LY,w-j))
        for i in range(w+1): r[i]+=p*t[i]
    return r
def mul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
S=((0,-1),(1,0)); T=((1,1),(0,1)); Ti=((1,-1),(0,1)); U=mul(T,S)
def B(P,Q,w): return sum(F((-1)**(w-j),comb(w,j))*P[j]*Q[w-j] for j in range(w+1))
def add(P,Q): return [x+y for x,y in zip(P,Q)]
def sub(P,Q): return [x-y for x,y in zip(P,Q)]
def nullspace(rows,n):
    rows=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]
        rows[r]=[x/rows[r][c] for x in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]!=0:
                f=rows[i][c]; rows[i]=[x-f*y for x,y in zip(rows[i],rows[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; out=[]
    for f in free:
        v=[F(0)]*n; v[f]=F(1)
        for i,c in enumerate(piv): v[c]=-rows[i][f]
        out.append(v)
    return out
def rank(M):
    n=len(M[0]) if M else 0
    return n-len(nullspace(M,n)) if M else 0
def unit(j,w): 
    v=[F(0)]*(w+1); v[j]=F(1); return v
for w in (2,4,10,12,16,22):
    cols=[]
    for j in range(w+1):
        b=unit(j,w)
        r1=add(b,act(b,S,w)); bu=act(b,U,w); r2=add(add(b,bu),act(bu,U,w))
        cols.append(r1+r2)
    rows=[[cols[j][i] for j in range(w+1)] for i in range(2*(w+1))]
    basis=nullspace(rows,w+1)
    R1=add(unit(3 if w>=3 else 1,w),[2*x for x in unit(w,w)]); R2=sub(unit(min(5,w),w),unit(0,w))
    invT=B(act(R1,T,w),act(R2,T,w),w)-B(R1,R2,w); invS=B(act(R1,S,w),act(R2,S,w),w)-B(R1,R2,w)
    M=((2,1),(0,3)); adj=((3,-1),(0,2))
    adjc=B(act(R1,M,w),R2,w)-B(R1,act(R2,adj,w),w)
    detc=B(act(R1,M,w),act(R2,M,w),w)-F(6)**w*B(R1,R2,w)
    def br(P,Q): return B(sub(act(P,T,w),act(P,Ti,w)),Q,w)
    G=[[br(p,q) for q in basis] for p in basis]
    antis=all(G[i][j]+G[j][i]==0 for i in range(len(basis)) for j in range(len(basis)))
    e=sub(unit(w,w),unit(0,w))
    print('w',w,'dimW',len(basis),'invT',invT,'invS',invS,'sym',B(R1,R2,w)-B(R2,R1,w),'adj',adjc,'det',detc,'antisym',antis,'rank',rank(G) if G else 0,
          '{e,.}=0:',all(br(e,q)==0 for q in basis),'{.,e}=0:',all(br(q,e)==0 for q in basis), 'e in W:', all(x==0 for x in add(e,act(e,S,w))))
