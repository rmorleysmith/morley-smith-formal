from mpmath import mp, mpf, mpc, gammainc, gamma, pi, findroot, nstr, identify, cos, acos, sqrt
from fractions import Fraction
mp.dps = 40
N = 300
# tau(n) from q * prod (1-q^n)^24
c = [0]*(N+1); c[0] = 1
for n in range(1, N+1):
    for _ in range(24):
        for k in range(N, n-1, -1):
            c[k] -= c[k-n]
tau = [0] + c[:N]          # tau[n] = coeff of q^n in q*prod
assert tau[1:8] == [1,-24,252,-1472,4830,-6048,-16744]
M = 40
def Lam(s):
    s = mpc(s); tot = mpc(0)
    for n in range(1, M+1):
        x = 2*pi*n
        tot += tau[n]*(x**(-s)*gammainc(s, x) + x**(-(12-s))*gammainc(12-s, x))
    return tot
def L(s): return (2*pi)**mpc(s)*Lam(s)/gamma(mpc(s))
print("tau(1..12):", tau[1:13])
print("check: direct sum L(12) =", nstr(sum(mpf(tau[n])/mpf(n)**12 for n in range(1,N+1)),20), " via Lambda:", nstr(L(12).real,20))
print("\nL(Delta, s) at integers:")
for s in range(1, 13):
    print(f"  s={s:2d}  L = {nstr(L(s).real, 18)}")
print("\ncentral value L(Delta,6) =", nstr(L(6).real, 25))
print("L(Delta, 6.5) =", nstr(L(mpf('6.5')).real, 15), "  L(Delta,7) =", nstr(L(7).real,15))
# zeros on the critical line: Lam(6+it) is real
def Z(t): return Lam(mpc(6, t)).real
zs = []; prev = Z(mpf('0.5')); t = mpf('0.5'); step = mpf('0.25')
while t < 40:
    t2 = t + step; cur = Z(t2)
    if prev*cur < 0:
        zs.append(findroot(Z, (t, t2), solver='anderson'))
    prev = cur; t = t2
print("\nzeros 6 + i*gamma, gamma < 40:")
print("  ", ", ".join(nstr(z, 12) for z in zs))
print("  |L(6+i*gamma_1)| =", nstr(abs(L(mpc(6, zs[0]))), 5))
# periods r_n = int_0^inf Delta(it) t^n dt = Lam(n+1)
r = [Lam(n+1).real for n in range(11)]
print("\nperiods r_n = n!/(2pi)^(n+1) L(Delta,n+1):")
for n in range(11): print(f"  r_{n} = {nstr(r[n], 18)}")
def rat(x): 
    f = Fraction(str(nstr(x, 30))).limit_denominator(10**7); return f, nstr(x - mpf(f.numerator)/f.denominator, 3)
print("\neven ratios r_n / r_2 (n = 0, 4, 6, 8, 10 by symmetry r_n = r_{10-n}):")
for n in (0, 2, 4): print("  r_%d/r_2 ="%n, *rat(r[n]/r[2]))
print("odd ratios r_n / r_1:")
for n in (1, 3, 5): print("  r_%d/r_1 ="%n, *rat(r[n]/r[1]))
print("symmetry r_n - r_{10-n}:", [nstr(r[n]-r[10-n], 3) for n in range(5)])
# Sato-Tate angles
print("\ntau(p) / (2 p^(11/2)) for small p:")
for p in (2,3,5,7,11,13,17,19,23,29,31):
    print(f"  p={p:2d} tau={tau[p]:>12d} ratio={nstr(mpf(tau[p])/(2*mpf(p)**mpf('5.5')), 6)}")
