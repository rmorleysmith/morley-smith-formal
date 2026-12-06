"""Numerical check of Manin's relation at level 11 (TauTrack/Manin/Level11.lean).

f = eta(z)^2 eta(11z)^2 = sum a(n) q^n.  F(z) = sum a(n)/(2 pi i n) q^n is the primitive of f
with F(i oo) = 0, so the period of gamma in Gamma0(11) is F(gamma z) - F(z) for any z.
Checks:
  * L(f, 1) = 2 sum a(n)/n exp(-2 pi n / sqrt 11)   (root number +1)
  * I = int_0^{i oo} f dz = L(f, 1)/(-2 pi i)
  * 5 I = period of gamma0 = (6 1; 11 2)
  * (1 + p - a(p)) I = sum_{b<p} int_0^{b/p} f, for p = 3, 5, 7 (each term via a matrix of Gamma0(11))
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, mpf as R

mp.dps = 30
N = 6000

def coeffs(N):
    # q * prod (1 - q^n)^2 (1 - q^{11 n})^2
    c = [0] * (N + 1)
    c[1] = 1
    poly = c[:]
    for n in range(1, N + 1):
        for e in (n, n, 11 * n, 11 * n):
            if e > N:
                continue
            for i in range(N, e - 1, -1):
                poly[i] -= poly[i - e]
    return poly

a = coeffs(N)
print("a(1..12) =", a[1:13])

def F(z):
    q = exp(2j * pi * z)
    s = mpc(0)
    qn = mpc(1)
    for n in range(1, N + 1):
        qn *= q
        if a[n]:
            s += a[n] / (2j * pi * n) * qn
    return s

def act(g, z):
    (A, B), (C, D) = g
    return (A * z + B) / (C * z + D)

def period(g, z):
    return F(act(g, z)) - F(z)

L1 = 2 * sum(mpf(a[n]) / n * exp(-2 * pi * n / sqrt(11)) for n in range(1, 400))
print("L(f,1) =", L1)
I = L1 / (-2j * pi)
print("I = L(f,1)/(-2 pi i) =", I)
# I = F(i oo) - F(0); F(0) = 2 F(i/sqrt 11) by the Fricke relation, so I = -2 F(i/sqrt11)
print("-2 F(i/sqrt 11)      =", -2 * F(1j / sqrt(11)))

g0 = ((6, 1), (11, 2))
z = mpc(-2, 1) / 11
print("period(gamma0)       =", period(g0, z), " at z and at another point:", period(g0, mpc(-0.18, 0.12)))
print("5 I                  =", 5 * I)

def gamma_for(b, p):
    # (u b; -11 w p) with u p + 11 w b = 1
    for w in range(-200, 201):
        r = 1 - 11 * w * b
        if r % p == 0:
            return ((r // p, b), (-11 * w, p))
    raise ValueError

for p in (3, 5, 7):
    lhs = (1 + p - a[p]) * I
    rhs = mpc(0)
    for b in range(1, p):
        g = gamma_for(b, p)
        # pick z with Im(z) and Im(g z) both reasonable: z = g^{-1}(x + i y) ~ near -d/c
        (A, B), (C, D) = g
        zz = mpc(-mpf(D) / C, mpf(1) / abs(C))
        rhs += period(g, zz)
    print(f"p={p}: a(p)={a[p]}, (1+p-a(p)) I = {lhs},  sum of periods = {rhs}")
