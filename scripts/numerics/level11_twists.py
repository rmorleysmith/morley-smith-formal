"""Twisted central values of f = eta(z)^2 eta(11z)^2 (TauTrack/Manin/Level11Twist.lean).

For a primitive character psi mod m with 11 not dividing m (here real: Kronecker symbols chi_d),
  g(psi) L(f x psi^{-1}, 1) = 2 pi i sum_{a mod m} psi(a) int_0^{a/m} f(z) dz      (Birch-Manin)
and each int_0^{a/m} f is a period, so g(psi) L(f x psi^{-1}, 1) lies in 2 pi i Lambda_f,
with Lambda_f = Z 5I + Z w  (I = int_0^{i oo} f, w = int_{-1/3}^0 f).
Check: L by the smoothed series L(1) = (1 + eps) sum chi(n) a(n)/n exp(-2 pi n/(m sqrt 11)),
eps = chi(-11) (root number of the twist, from memory: w(f x chi) = w(f) chi(-N), w(f) = +1),
against the period side, and print the coordinates of the period in the basis (5I, w).
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, matrix, lu_solve
mp.dps = 25
N = 3000

def coeffs(N):
    poly = [0] * (N + 1); poly[1] = 1
    for n in range(1, N + 1):
        for e in (n, n, 11 * n, 11 * n):
            if e > N: continue
            for i in range(N, e - 1, -1):
                poly[i] -= poly[i - e]
    return poly
a = coeffs(N)

def F(z):
    q = exp(2j * pi * z); s = mpc(0); qn = mpc(1)
    for n in range(1, N + 1):
        qn *= q
        if a[n]: s += a[n] / (2j * pi * n) * qn
    return s

def act(g, z):
    (A, B), (C, D) = g
    return (A * z + B) / (C * z + D)

L1 = 2 * sum(mpf(a[n]) / n * exp(-2 * pi * n / sqrt(11)) for n in range(1, 400))
I0 = L1 / (-2j * pi)

def egcd(x, y):
    if y == 0: return (x, 1, 0)
    g, u, v = egcd(y, x % y); return (g, v, u - (x // y) * v)

def F_cusp(num, den):
    # cusp num/den in lowest terms, 11 not dividing den: equivalent to 0
    g, u, w = egcd(den, 11 * num)
    u, w = u * g, w * g
    (A, B), (C, D) = ((u, num), (-11 * w, den))
    zz = mpc(-mpf(D) / C, mpf(1) / abs(C)) if C != 0 else mpc(0, 1)
    return -I0 + F(act(((A, B), (C, D)), zz)) - F(zz)

w = F_cusp(0, 1) - F_cusp(-1, 3)
print("5 I =", 5 * I0, "  w =", w)

def jacobi_symbol(a, n):
    # Jacobi symbol (a/n) for odd n > 0, by quadratic reciprocity
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: res = -res
        a %= n
    return res if n == 1 else 0

def kronecker(d, n):
    # Kronecker symbol (d/n) for n > 0
    from math import gcd
    if gcd(d, n) != 1: return 0
    res = 1
    while n % 2 == 0:
        n //= 2
        res *= 1 if d % 8 in (1, 7) else -1
    if n == 1: return res
    return res * int(jacobi_symbol(d % n, n))

from math import gcd
for d in (-3, -4, 5, -7, -8, 8, 12, 13, -15, 17, -19, -20, 21, -23, -24, 24, 28, 29, -31, 37, 40, 41):
    m = abs(d)
    if m % 11 == 0: continue
    chi = lambda n, d=d, m=m: 0 if gcd(n, m) != 1 else kronecker(d, n % m)
    eps = chi((-11) % m)
    Lser = (1 + eps) * sum(mpf(chi(n) * a[n]) / n * exp(-2 * pi * n / (m * sqrt(11))) for n in range(1, 2500))
    g = sum(chi(t) * exp(2j * pi * t / m) for t in range(m))
    S = sum(chi(t) * (F_cusp(t, m) - F_cusp(0, 1)) for t in range(1, m) if gcd(t, m) == 1)
    lhs = g * Lser
    rhs = 2j * pi * S
    # coordinates of S in basis (5I, w):  S = x 5I + y w
    M = matrix([[mpf(0), w.real], [(5 * I0).imag, w.imag]])
    sol = lu_solve(M, matrix([S.real, S.imag]))
    print(f"d={d:4d} m={m:3d} chi(-11)={eps:+d}  L(f x chi,1)={float(Lser.real): .12f}  "
          f"|gL - 2 pi i S|={float(abs(lhs - rhs)):.1e}  S = {float(sol[0]):+.6f}*5I {float(sol[1]):+.6f}*w"
          f"   L*sqrt(m)/Omega={float(Lser.real * sqrt(m) / (5 * L1)):+.6f}")
