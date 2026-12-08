"""11.4.a.a and E4 mod (61, sqrt3 - 8), exact integer checks to n = 400.

g = eta(z)^2 eta(11z)^2, E2* = E2(z) - 11 E2(11z). Asserts the weight-4 identity
61 E2*^2 = 50 E4 + 6050 E4(11z) + 8064 g^2 - 1728 g E2*, integrality of h = (6g^2 - g E2*)/10,
the congruence h + 8 g^2 = sigma3(n) - sigma3(n/11) mod 61, multiplicativity of a_n = h + sqrt3 g^2
and the T2 recursion. Lean: tau-track/TauTrack/EisensteinCongruences/ElevenFourCongruence.lean.
"""
from sympy import divisor_sigma as ds
N=400
# g = q prod (1-q^n)^2 (1-q^{11n})^2
g=[0]*(N+1); g[1]=1
for n in range(1,N+1):
    for e,step in ((2,n),(2,11*n)):
        if step>N: continue
        for _ in range(e):
            for i in range(N,step-1,-1): g[i]-=g[i-step]
def sstar(n): return ds(n,1)-(11*ds(n//11,1) if n%11==0 else 0)
E=[-10]+[-24*sstar(n) for n in range(1,N+1)]
def mul(a,b): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
G2=mul(g,g); GE=mul(g,E); EE=mul(E,E)
def s3(n): return ds(n,3) if n>0 else 0
# identity 61 EE = 50 E4 + 6050 E4(11z) + 8064 G2 - 1728 GE
E4=[1]+[240*s3(n) for n in range(1,N+1)]
E4b=[ (E4[n//11] if n%11==0 else 0) for n in range(N+1)]
assert all(61*EE[n]==50*E4[n]+6050*E4b[n]+8064*G2[n]-1728*GE[n] for n in range(N+1))
# h integral
assert all((6*G2[n]-GE[n])%10==0 for n in range(N+1))
h=[(6*G2[n]-GE[n])//10 for n in range(N+1)]
print("h",h[:12]); print("G2",G2[:12])
assert all((h[n]+8*G2[n]-(s3(n)-(s3(n//11) if n%11==0 else 0)))%61==0 for n in range(1,N+1))
# eigen: a(mn)=a(m)a(n) coprime, as pairs in Z[sqrt3]
def m3(x,y): return (x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
a=[(h[n],G2[n]) for n in range(N+1)]
from math import gcd
assert all(a[m*n]==m3(a[m],a[n]) for m in range(1,20) for n in range(1,20) if gcd(m,n)==1 and m*n<=N)
# T2 eigen: a(2m)+8a(m/2) = a2 a(m)
for m in range(1,N//2+1):
    lhs=(a[2*m][0]+(8*a[m//2][0] if m%2==0 else 0), a[2*m][1]+(8*a[m//2][1] if m%2==0 else 0))
    assert lhs==m3(a[2],a[m]),m
print("a2..a11",a[2:12])
print("all checks pass to",N)
