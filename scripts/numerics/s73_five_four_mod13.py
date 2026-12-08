"""Level 5: 5.4.a.a and E4 mod 13, exact integer checks to n = 400.

f = eta(z)^4 eta(5z)^4, E2* = E2(z) - 5 E2(5z). Asserts the weight-4 identity
13 E2*^2 = 8 E4 + 200 E4(5z) + 576 f, the congruence a_n(f) = sigma3(n) - sigma3(n/5) mod 13,
multiplicativity, the T2 recursion, a_5 = -5 (Fricke sign +1), and LMFDB's first coefficients.
Lean: tau-track/TauTrack/EisensteinCongruences/FiveFourCongruence.lean, EisensteinCongruences/FiveFourFricke.lean.
"""
from math import gcd
from sympy import divisor_sigma as ds
N=400
# f = q prod (1-q^n)^4 (1-q^{5n})^4
f=[0]*(N+1); f[1]=1
for n in range(1,N+1):
    for e,step in ((4,n),(4,5*n)):
        if step>N: continue
        for _ in range(e):
            for i in range(N,step-1,-1): f[i]-=f[i-step]
assert f[1:11]==[1,-4,2,8,-5,-8,6,0,-23,20]
def sstar(n): return ds(n,1)-(5*ds(n//5,1) if n%5==0 else 0)
E=[-4]+[-24*sstar(n) for n in range(1,N+1)]
def mul(a,b): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
EE=mul(E,E)
def s3(n): return ds(n,3) if n>0 else 0
E4=[1]+[240*s3(n) for n in range(1,N+1)]
E4b=[(E4[n//5] if n%5==0 else 0) for n in range(N+1)]
assert all(13*EE[n]==8*E4[n]+200*E4b[n]+576*f[n] for n in range(N+1))
assert all((f[n]-(s3(n)-(s3(n//5) if n%5==0 else 0)))%13==0 for n in range(1,N+1))
# Hecke: multiplicative, T2 recursion a(2m) + 8 a(m/2) = a2 a(m), U5: a(5m) = a5 a(m)
assert all(f[m*n]==f[m]*f[n] for m in range(1,25) for n in range(1,25) if gcd(m,n)==1 and m*n<=N)
assert all(f[2*m]+(8*f[m//2] if m%2==0 else 0)==f[2]*f[m] for m in range(1,N//2+1))
assert all(f[5*m]==f[5]*f[m] for m in range(1,N//5+1))
# a_5 = -5^{k/2-1} eps_5 with eps_5 = +1
assert f[5]==-5
print("f",f[1:16]); print("all checks pass to",N)
