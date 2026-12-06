"""Spectral expansion of the Hecke kernels of the non-split Plücker sum, checked at weight 12.

`SiegelEisenstein/LagrangianHeckeSum.lean` writes the corrected tau^2 coefficient of the degree-2 Plücker series
of weight k as  sum_{x != 0} (k+1)(2k-1) x^2 K_{k+2, x^2}(z, w),  with

    K_{kappa, n}(z1, z2) = sum_{ad - bc = n, (a,b,c,d) primitive} (c z1 z2 + d z1 + a z2 + b)^(-kappa).

The full sum over all ad - bc = m is Zagier's kernel omega_m (Zagier 1977, "Modular forms whose
Fourier coefficients involve zeta-functions of quadratic fields", Sec. 5). Unfolding against the
reproducing kernel of S_kappa gives

    omega_m = C_kappa m^(1 - kappa) sum_f a_f(m) f(z1) f(z2) / (f, f),
    C_kappa = (-1)^(kappa/2) pi / (2^(kappa-3) (kappa - 1)),

with (f, f) = int_{SL2(Z)\\H} |f|^2 y^kappa dx dy / y^2, and
K_{kappa,n} = sum_{d^2 | n} mu(d) d^(-kappa) omega_{n/d^2}.  Summing over x:

    sum_{x>=1} x^(2j) K_{kappa, x^2} = C_kappa / zeta(kappa - 2j)
        * sum_f [sum_y a_f(y^2) y^(2j + 2 - 2 kappa)] f(z1) f(z2) / (f, f),

and sum_y a_f(y^2) y^(-s) = L(Sym^2 f, s) / zeta(2s - 2 kappa + 2).  At kappa = 12, S_12 = C Delta,
so every kernel must be a constant times Delta(z1) Delta(z2).  The script asserts:

  1. K_{12,n} / (Delta Delta) is the same at three pairs of points (the kernel is a cusp form);
  2. its value is the predicted constant for n = 1, 2, 3, 4, 6, 9 (normalisation and Hecke part);
  3. j = 1, kappa = 12: sum_x x^2 K_{12,x^2} = C_12 / zeta(10) * L(Sym^2 Delta, 20)/zeta(18)
     * Delta Delta / (Delta, Delta), the corrected tau^2 coefficient of the weight-10 series;
  4. j = 0, kappa = 12: the tau^0 non-split part of the weight-12 series, with L(Sym^2 Delta, 22),
     the shape of Garrett's pullback formula (Garrett 1984).
"""

from cmath import exp
from math import gcd, pi

import mpmath as mp

KAPPA = 12
PETERSSON_DELTA = 1.035362056804320922347816812e-6  # (Delta, Delta), measure dx dy / y^2


def tau_list(N):
    """tau(0..N) from q * prod (1 - q^n)^24 via the power recurrence on the pentagonal series."""
    p = [0] * (N + 1)
    k = 0
    while True:
        done = True
        for s in (1, -1):
            m = k * (3 * k - s) // 2 if k else 0
            if m <= N:
                p[m] = (-1) ** k
                done = False
            if k == 0:
                break
        if done and k > 0:
            break
        k += 1
    nz = [i for i in range(1, N + 1) if p[i]]
    F = [0] * (N + 1)
    F[0] = 1
    for n in range(1, N + 1):
        acc = 0
        for i in nz:
            if i > n:
                break
            acc += (25 * i - n) * p[i] * F[n - i]
        F[n] = acc // n
    return [0] + F[:N]  # tau(n) = F[n - 1]


TAU = tau_list(2600)
assert TAU[1:6] == [1, -24, 252, -1472, 4830]
assert TAU[12] == -370944


def delta(z):
    q = exp(2j * pi * z)
    return sum(TAU[n] * q ** n for n in range(1, 60))


def zeta(s):
    return float(mp.zeta(s))


def mobius(n):
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    return -res if m > 1 else res


def ext_gcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = ext_gcd(b, a % b)
    return g, y, x - (a // b) * y


def kernel(n, z1, z2, R, primitive=True):
    """sum over ad - bc = n, max |entry| <= R, of (c z1 z2 + d z1 + a z2 + b)^(-KAPPA)."""
    total = 0j
    for c in range(-R, R + 1):
        for d in range(-R, R + 1):
            if c == 0 and d == 0:
                continue
            g, u, v = ext_gcd(d, -c)  # d*u - c*v = g
            if n % g:
                continue
            a0, b0 = u * (n // g), v * (n // g)
            sa, sb = c // g, d // g  # (a, b) = (a0 + t sa, b0 + t sb)
            step = max(abs(sa), abs(sb))
            # centre t so that a, b are small
            t0 = -round((a0 * sa + b0 * sb) / (sa * sa + sb * sb))
            span = 2 * R // step + 2
            for t in range(t0 - span, t0 + span + 1):
                a, b = a0 + t * sa, b0 + t * sb
                if abs(a) > R or abs(b) > R:
                    continue
                if primitive and gcd(gcd(a, b), gcd(c, d)) != 1:
                    continue
                total += (c * z1 * z2 + d * z1 + a * z2 + b) ** (-KAPPA)
    return total


C12 = (-1) ** (KAPPA // 2) * pi / (2 ** (KAPPA - 3) * (KAPPA - 1))


def predicted_ratio(n):
    """K_{12,n} / (Delta(z1) Delta(z2)) from the spectral expansion."""
    s = 0.0
    d = 1
    while d * d <= n:
        if n % (d * d) == 0:
            m = n // (d * d)
            s += mobius(d) * d ** (-KAPPA) * m ** (1 - KAPPA) * TAU[m]
        d += 1
    return C12 * s / PETERSSON_DELTA


POINTS = [(1j, 1j), (0.3 + 1.1j, -0.2 + 0.9j), (0.45 + 0.95j, 0.1 + 1.3j)]
R = 40

ratios = {}
for n in (1, 2, 3, 4, 6, 9):
    vals = []
    for z1, z2 in POINTS:
        vals.append(kernel(n, z1, z2, R) / (delta(z1) * delta(z2)))
    pred = predicted_ratio(n)
    spread = max(abs(v - vals[0]) for v in vals) / abs(vals[0])
    rel = abs(vals[0] - pred) / abs(pred)
    print(f"n = {n}: K/(DD) = {vals[0].real:+.12e} (imag {vals[0].imag:+.1e}), "
          f"predicted {pred:+.12e}, spread {spread:.1e}, rel err {rel:.1e}")
    assert spread < 1e-8, "kernel is not a multiple of Delta Delta"
    assert rel < 1e-8, "normalisation or Hecke part off"
    ratios[n] = vals[0]

# Dirichlet series of a(y^2)
def sym2_partial(s, Y=50):
    return sum(TAU[y * y] * y ** (-s) for y in range(1, Y + 1))


for j, label in ((1, "tau^2 corrected, weight-10 series"), (0, "tau^0 non-split, weight-12 series")):
    s = 2 * KAPPA - 2 - 2 * j
    lhs = 0j
    for x in range(1, 7 if j else 9):
        n = x * x
        r = ratios.get(n)
        if r is None:
            z1, z2 = POINTS[0]
            r = kernel(n, z1, z2, R) / (delta(z1) * delta(z2))
        lhs += x ** (2 * j) * r
    L_sym2 = zeta(2 * s - 2 * KAPPA + 2) * sym2_partial(s)
    rhs = C12 / zeta(KAPPA - 2 * j) * sym2_partial(s) / PETERSSON_DELTA
    rel = abs(lhs - rhs) / abs(rhs)
    print(f"j = {j} ({label}): sum_x x^{2*j} K/(DD) = {lhs.real:+.10e}, "
          f"C/zeta({KAPPA - 2*j}) L(Sym^2 Delta, {s})/zeta({2*s - 2*KAPPA + 2})/(D,D) = {rhs:+.10e}, "
          f"rel err {rel:.1e};  L(Sym^2 Delta, {s}) = {L_sym2:.12f}")
    assert rel < 1e-6

print("all assertions passed")
