"""S54 strand K: Kronecker's first limit formula in the normalisation of `KroneckerLimit/`, numerically (mpmath).

E*(z, s) = sum_{(c,d) != 0} y^s / |cz + d|^{2s}   (TauTrack `realEisenstein`, residue pi at s = 1).

Claim:  E*(z, s) = pi/(s - 1) + 2 pi (gamma - log 2 - log(sqrt(y) |eta(z)|^2)) + O(s - 1).

Method: the Chowla-Selberg/Fourier splitting, exact for Re s > 1/2 apart from the Bessel tail:
 E* = 2 zeta(2s) y^s + 2 sqrt(pi) Gamma(s - 1/2)/Gamma(s) zeta(2s - 1) y^{1-s}
      + (4 pi^s / Gamma(s)) sqrt(y) sum_{n >= 1} n^{s-1/2} sigma_{1-2s}(n) K_{s-1/2}(2 pi n y) * 2cos(2 pi n x).
Evaluated at s = 1 + h for small h, minus pi/h, against the claimed constant; also the s = 1 split
 sum_{c != 0} [ sum_d y/|cz+d|^2 - pi/|c| ] = -4 pi log |prod (1 - q^n)|   (closed form via coth/cot).
Run: python3 scripts/numerics/s54_kronecker.py
"""
from mpmath import mp, mpf, mpc, pi, gamma, zeta, besselk, sqrt, log, exp, cos, euler, sinh, cosh, nsum, inf, fabs

mp.dps = 30


def sigma(n, a):
    return sum(mpf(d) ** a for d in range(1, n + 1) if n % d == 0)


def Estar(x, y, s, N=60):
    t = 2 * zeta(2 * s) * y ** s + 2 * sqrt(pi) * gamma(s - mpf(1) / 2) / gamma(s) * zeta(2 * s - 1) * y ** (1 - s)
    t += (4 * pi ** s / gamma(s)) * sqrt(y) * sum(
        mpf(n) ** (s - mpf(1) / 2) * sigma(n, 1 - 2 * s) * besselk(s - mpf(1) / 2, 2 * pi * n * y) * 2 * cos(2 * pi * n * x)
        for n in range(1, N))
    return t


def abs_eta(x, y, N=200):
    q = exp(2j * pi * mpc(x, y))
    p = q ** (mpf(1) / 24)
    for n in range(1, N):
        p *= (1 - q ** n)
    return abs(p)


for (x, y) in [(0, 1), (mpf(-1) / 2, sqrt(3) / 2), (mpf("0.3"), mpf("0.8")), (mpf("0.1"), mpf("2.5"))]:
    claim = 2 * pi * (euler - log(2) - log(sqrt(y) * abs_eta(x, y) ** 2))
    vals = []
    for h in [mpf("1e-6"), mpf("1e-8")]:
        vals.append(Estar(x, y, 1 + h) - pi / h)
    # the split at s = 1
    lhs = 0
    for c in range(1, 400):
        a, u = c * y, c * x
        F = (pi / a) * sinh(2 * pi * a) / (cosh(2 * pi * a) - cos(2 * pi * u))
        lhs += 2 * (y * F - pi / c)
    q = exp(2j * pi * mpc(x, y))
    prodlog = sum(log(abs(1 - q ** n)) for n in range(1, 400))
    print(f"z = {float(x):+.3f} + {float(y):.3f}i:  E* - pi/h at h=1e-6, 1e-8: {float(vals[0]):.10f}, {float(vals[1]):.10f};"
          f"  claim {float(claim):.10f};  split {float(lhs):.12f} vs -4pi log|prod| {float(-4 * pi * prodlog):.12f}")
