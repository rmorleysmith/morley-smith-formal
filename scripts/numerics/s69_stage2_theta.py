"""S69 stage 2: the weight-two theta of the weight-one Eisenstein series, and its inversion.

For z = x + iy and v = (c, d): Q_z(v) = |cz + d|^2 / y, P_z(v) = c conj(z) + d, f_t(v) = P_z(v) e^{-pi t Q_z(v)}.
Fourier transform on R^2 (F f(xi) = int e^{-2 pi i <v, xi>} f(v) dv):  F f_t = t^{-2} f_{1/t} o J, J(xi1, xi2) = (xi2, -xi1).
For a weight phi on (Z/N)^2, Theta_phi(t) = sum_v phi(v) f_t(v) satisfies
    Theta_phi(t) = N^{-3} t^{-2} Theta_{phi'}(1 / (t N^2)),   phi'(w) = sum_r phi(r) e((r2 w1 - r1 w2) / N)
(the symplectic finite Fourier transform). P_z(0) = 0, so there is no constant term.
Mellin: int_0^oo Theta_phi(t) t^{s-1} dt = pi^{-s} Gamma(s) E_phi(z, s),  E_phi(z, s) = sum_{v != 0} phi(v) P_z(v) Q_z(v)^{-s},
and E_phi(z, s) = y * sum phi(v) (cz + d)^{-1} (y / |cz + d|^2)^{s - 1}: the weight-one Eisenstein series at s - 1.

Exact (asserted): for N = 144 and phi = [144 | c] chi_{-4}(d), phi'(w) = 36 g(chi_{-4}) chi_{-4}(w1 / 36) [36 | w1], g = 2i,
computed in Z[zeta_144] (polynomials mod the 144th cyclotomic polynomial).
Floating (printed, not asserted): the inversion at sample z, t, for random weights phi and for this phi, with mpmath.

Run: python3 scripts/numerics/s69_stage2_theta.py
"""
import random
from sympy import Poly, cyclotomic_poly, symbols
import mpmath as mp

# ---- exact: the symplectic transform of [N | c] chi(d) -------------------------------------------
N, M, K = 144, 4, 36
chi = lambda n: [0, 1, 0, -1][n % 4]
X = symbols('X')
PHI = Poly(cyclotomic_poly(N, X), X)


def zeta_pow(k):
    return Poly(X ** (k % N), X).rem(PHI)


g = Poly(0, X)  # Gauss sum of chi_{-4}: sum_r chi(r) e(r/4) = e(1/4) - e(3/4) = 2i, with e(1/4) = zeta^36
for r in range(M):
    g += chi(r) * zeta_pow(r * K)
g = g.rem(PHI)
for w1 in range(N):
    for w2 in (0, 1, 5):
        lhs = Poly(0, X)
        for r2 in range(N):
            if chi(r2):
                lhs += chi(r2) * zeta_pow(r2 * w1)
        lhs = lhs.rem(PHI)
        rhs = (K * chi(w1 // K) * g).rem(PHI) if w1 % K == 0 else Poly(0, X)
        assert (lhs - rhs).rem(PHI).is_zero, (w1, w2)
print("exact: phi' = 36 g(chi_-4) chi_-4(w1/36) [36 | w1] for phi = [144 | c] chi_-4(d), g = 2i")

# ---- floating: the inversion --------------------------------------------------------------------
mp.mp.dps = 40


def theta(phi, Nn, z, t, R):
    x, y = mp.re(z), mp.im(z)
    s = mp.mpc(0)
    for c in range(-R, R + 1):
        for d in range(-R, R + 1):
            w = phi(c % Nn, d % Nn)
            if w == 0:
                continue
            Q = ((c * x + d) ** 2 + (c * y) ** 2) / y
            s += w * (c * mp.conj(z) + d) * mp.exp(-mp.pi * t * Q)
    return s


def dual(phi, Nn):
    tab = {}
    for w1 in range(Nn):
        for w2 in range(Nn):
            tab[(w1, w2)] = sum(phi(r1, r2) * mp.expjpi(2 * mp.mpf(r2 * w1 - r1 * w2) / Nn)
                                for r1 in range(Nn) for r2 in range(Nn))
    return lambda a, b: tab[(a % Nn, b % Nn)]


random.seed(1)
for Nn in (1, 3, 5):
    vals = {(a, b): mp.mpc(random.randint(-3, 3), random.randint(-3, 3)) for a in range(Nn) for b in range(Nn)}
    phi = lambda a, b, v=vals: v[(a, b)]
    phid = dual(phi, Nn)
    z = mp.mpc('0.31', '1.17')
    t = mp.mpf('0.7')
    lhs = theta(phi, Nn, z, t, 40)
    rhs = mp.mpf(Nn) ** -3 * t ** -2 * theta(phid, Nn, z, 1 / (t * Nn ** 2), 60)
    print(f"N = {Nn}: |Theta_phi(t) - N^-3 t^-2 Theta_phi'(1/(t N^2))| = {mp.nstr(abs(lhs - rhs), 3)}  (|lhs| = {mp.nstr(abs(lhs), 5)})")

# the level-144 weight, through its exact dual
phi144 = lambda a, b: chi(b) if a % N == 0 else 0
phi144d = lambda a, b: K * 2j * chi(a // K) if a % K == 0 else 0
z = mp.mpc('0.2', '0.9')
t = mp.mpf(1) / N * mp.mpf('1.3')
lhs = theta(phi144, N, z, t, 60)
rhs = mp.mpf(N) ** -3 * t ** -2 * theta(phi144d, N, z, 1 / (t * N ** 2), 60)
print(f"N = 144, chi_-4: residual {mp.nstr(abs(lhs - rhs), 3)} (|lhs| = {mp.nstr(abs(lhs), 5)})")
