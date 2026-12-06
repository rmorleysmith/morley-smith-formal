"""Numerical check of Haberland's formula for Delta (weight 12), and of the
one-cusp derivation through the standard fundamental domain D = {|x| <= 1/2, |z| >= 1}.

Conventions (Pasol-Popa, arXiv 1202.5802, Section 3, Theorem 3.2(a)):
  rho_f(X) = int_0^{i oo} f(t) (t - X)^w dt,  w = k - 2
  (f, g)   = int_D f(z) conj(g(z)) y^k dx dy / y^2
  <sum a_n X^n, sum b_n X^n> = sum (-1)^(w-n) binom(w,n)^(-1) a_n b_(w-n)
  P|T(X) = P(X+1), P|T^-1(X) = P(X-1)
  6 C_k (f, g) = <rho_f|(T - T^-1), conj(rho_g)>,  C_k = -(2i)^(k-1)
One-cusp derivation (mine, 19 Nov 2026): Stokes on D with F(z) = int_{i oo}^z f(t)(t - zbar)^w dt
gives C_k (f, g) = - int_rho^i rho_f(conj tau) conj(g(tau)) d(conj tau), rho = e^(2 pi i/3).
"""
from mpmath import mp, mpf, mpc, binomial, gammainc, exp, pi, quad, sqrt, conj, factorial, fsum

mp.dps = 30
N = 60
k, w = 12, 10

# tau(n) from q prod (1-q^n)^24
c = [0] * (N + 1); c[0] = 1
for n in range(1, N + 1):
    for _ in range(24):
        for m in range(N, n - 1, -1):
            c[m] -= c[m - n]
tau = [0] + c[:N]          # tau[n] = coefficient of q^n in q * prod
assert tau[1:6] == [1, -24, 252, -1472, 4830]

def Delta(z):
    q = exp(2j * pi * z)
    return fsum(tau[n] * q**n for n in range(1, N + 1))

# moments m_n = int_0^{i oo} Delta(t) t^n dt = i^(n+1) int_0^oo Delta(iy) y^n dy
def J(n):  # int_1^oo Delta(iy) y^n dy
    return fsum(tau[m] * gammainc(n + 1, 2 * pi * m) / (2 * pi * m)**(n + 1) for m in range(1, N + 1))
mom = [(1j)**(n + 1) * (J(n) + J(w - n)) for n in range(w + 1)]
# rho(X) = sum_n binom(w,n) m_n (-X)^(w-n): coefficient list a[j] of X^j
a = [mpc(0)] * (w + 1)
for n in range(w + 1):
    a[w - n] += binomial(w, n) * mom[n] * (-1)**(w - n)

def shift(p, s):  # P(X + s)
    out = [mpc(0)] * (w + 1)
    for j, cj in enumerate(p):
        for i in range(j + 1):
            out[i] += cj * binomial(j, i) * mpf(s)**(j - i)
    return out

def pair(p, q):
    return fsum((-1)**(w - n) / binomial(w, n) * p[n] * q[w - n] for n in range(w + 1))

def ev(p, x):
    return fsum(cj * x**j for j, cj in enumerate(p))

Ck = -(2j)**(k - 1)
lhs_pet = None
# Petersson norm over D
def inner(y):
    if y >= 1:
        return fsum(tau[n]**2 * exp(-4 * pi * n * y) for n in range(1, N + 1)) * y**10
    x0 = sqrt(1 - y * y)
    f = lambda x: abs(Delta(mpc(x, y)))**2 * y**10
    return quad(f, [-0.5, -x0]) + quad(f, [x0, 0.5])
pet = quad(inner, [sqrt(3) / 2, 1, 2, 4, mp.inf])
print("(Delta, Delta)                    =", pet)

TmTi = [u - v for u, v in zip(shift(a, 1), shift(a, -1))]
rhs = pair(TmTi, [conj(x) for x in a])
print("6 C_k (Delta,Delta)               =", 6 * Ck * pet)
print("<rho|(T - T^-1), conj rho>        =", rhs)

# one-cusp derivation: - int_rho^i rho(conj tau) conj Delta(tau) d(conj tau), along the unit circle
def arc(th):  # tau = e^{i th}, th from 2pi/3 down to pi/2
    t = exp(1j * th)
    dtb = conj(1j * t)  # d(conj tau)/d th
    return ev(a, conj(t)) * conj(Delta(t)) * dtb
oc = -quad(arc, [2 * pi / 3, pi / 2])
print("C_k (Delta,Delta)                 =", Ck * pet)
print("-int_rho^i rho(tbar) conj(D) dtbar =", oc)
