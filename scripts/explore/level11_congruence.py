"""Exact check of the 11.4.a.a Eisenstein congruence mod (61, sqrt3 - 8) and its Hecke recursion.

Builds S_4(Gamma_0(11)) from eta(t)^2 eta(11t)^2 and E_2(t) - 11 E_2(11t), diagonalises T_2 (eigenvalue
1 + sqrt3), and checks a(n) = sigma_3(n) - sigma_3(n/11) mod the prime for n < 150, a(11) = -11, and
a(2n) = a(2)a(n) - 8a(n/2). Pure Python (fractions); numbers in Q(sqrt3) are pairs (x, y) = x + y sqrt3.
"""
from fractions import Fraction as F
N=150
def sig(n,k): return sum(d**k for d in range(1,n+1) if n%d==0) if n>0 else 0
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): c[i+j]+=x*b[j]
    return c
eta=[1]+[0]*(N-1)
for n in range(1,N):
    eta=[eta[i]-(eta[i-n] if i>=n else 0) for i in range(N)]
dil=lambda a,m:[a[i//m] if i%m==0 else 0 for i in range(N)]
f2=mul([0,1]+[0]*(N-2),mul(mul(eta,eta),mul(dil(eta,11),dil(eta,11))))
g=[F(1)]+[F(12,5)*(sig(n,1)-(11*sig(n//11,1) if n%11==0 else 0)) for n in range(1,N)]
A=mul(f2,g); B=mul(f2,f2)
T2=lambda h:[h[2*n]+(8*h[n//2] if n%2==0 else 0) for n in range(N//2)]
co=lambda h:(h[1],h[2]-h[1]*A[2])
(a,c),(b,d)=co(T2(A)),co(T2(B))   # matrix [[a,b],[c,d]] columns = images
tr,det=a+d,a*d-b*c; disc=tr*tr-4*det
print("T2: trace",tr,"det",det,"disc",disc)   # eigen = tr/2 ± sqrt(disc)/2
# disc = 12 -> eigen = tr/2 ± sqrt3
assert disc==12
# eigenvector for lam = tr/2 + s, s=sqrt3: (M - lam)v=0 -> v = (b, lam - a); normalise first coord 1
# represent x + y*sqrt3 as (x,y)
lam=(tr/2,F(1)); 
vx=(b,F(0)); vy=(lam[0]-a,lam[1])
# f = vx*A + vy*B, then divide by f[1]=b
f=[((b*A[n]+vy[0]*B[n])/b,(vy[1]*B[n])/b) for n in range(N)]
print("a(2)=",f[2],"a(11)=",f[11],"a(3)=",f[3],"a(5)=",f[5])
def modp(x):  # x+y*sqrt3 with sqrt3->8 mod 61
    v=x[0]+8*x[1]; return v.numerator*pow(v.denominator,-1,61)%61
bad=[n for n in range(1,N) if (modp(f[n])-(sig(n,3)-(sig(n//11,3) if n%11==0 else 0)))%61]
print("congruence failures n<",N,":",bad)
# Hecke recursion check at p=2,3 and multiplicativity
def mulq(x,y): return (x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
ok=all(f[2*n] == tuple(u+v for u,v in zip(mulq(f[2],f[n]), (( -8*f[n//2][0], -8*f[n//2][1]) if n%2==0 else (0,0)))) for n in range(1,N//2))
print("T2 recursion a(2n)=a(2)a(n)-8a(n/2):",ok)
print("11^4-1 =",11**4-1, " a(11) vs 11^3 mod 61:", modp(f[11]), 11**3%61)
