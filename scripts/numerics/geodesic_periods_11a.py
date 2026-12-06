r"""Closed geodesics on X_0(11): the real-quadratic twin of the Heegner points (S48 stage 8(c); probe written on
26 Nov 2026, on the question of Ramanujan, secants and geodesics). Needs mpmath.

f = eta(z)^2 eta(11z)^2 = sum a_n q^n, phi(tau) = 2 pi i int_{i oo}^{tau} f = sum (a_n/n) q^n, Lambda = Z Omega + Z omega2
(heegner_points_11a.py; Omega = 5 L(f, 1)).

Objects. D > 0 a fundamental discriminant in which 11 splits. Q = [11, b, c] a form with b^2 - 44 c = D. Its
automorph gamma_Q = [[(t - b u)/2, -c u], [11 u, (t + b u)/2]] in Gamma_0(11), (t, u) the least solution of
t^2 - D u^2 = 4. The semicircle joining the two real roots of Q maps to a closed geodesic on X_0(11); gamma_Q moves a
point once round it. Its period is p(Q) = phi(gamma_Q tau) - phi(tau), the same for every tau, an element of Lambda.
For the discriminants below the class number is 1; there is one narrow class when the fundamental unit has norm -1,
and two, Q and Q' = [-11, b, -c], when it has norm +1.

Asserts (30 digits; N = 3200 coefficients; integrality to 1e-10, the law to 1e-11; the margin was tightened from
1e-6 when stage 8(c) recorded the script: the observed errors are below 1.1e-12, and below 1e-28 for D <= 93):
A. sech: sum_n sech(pi n t) = theta(e^{-pi t})^2 (t = 1, 7/5), and at t = 1 the value is sqrt(2) varpi / pi,
   varpi = pi / AGM(1, sqrt 2). (Ramanujan's phi(q)^2; the generating series of r_2, S48 stage 4.)
B. The secant Dirichlet series psi_2(alpha) = sum sec(pi n alpha) / n^2 at alpha = sqrt 2, sqrt 6: the partial sums to
   200000 are within 1e-4 of -pi^2/3 and 2 pi^2/3 (the values of Lalin-Rodrigue-Rogers, [memory]; a weak numerical
   check, the series converges slowly).
C. For D = 5, 12, 37, 53, 56, 69, 92, 93, 133, 141, 152, 188, 213:
   - p(Q) = m Omega + n omega2 with m, n integers;
   - norm -1: p(Q) is real (n = 0); norm +1: p(Q') is the complex conjugate of p(Q);
   - the class sum P_D (p(Q), or p(Q) + p(Q')) is an integer multiple of Omega, and
     **P_D^2 = sqrt(D) L(f, 1) L(f x chi_D, 1)**, that is, L(f x chi_D, 1) sqrt(D) / Omega = 5 (P_D / Omega)^2,
     with L(f x chi_D, 1) = 2 sum a_n chi_D(n)/n exp(-2 pi n / (D sqrt 11)) (root number +1).
   P_D / Omega = 1, 1, 1, 2, -2, 3, 1, -1, 2, -2, 2, 2, 1.

D. For D = 5: L(f x chi_5, 1) = 2.838038282044296 and sqrt(5) L(f x chi_5, 1) = 25 L(f, 1) = 6.346046521397767
   (to 1e-25); this case is a theorem in Lean (TauTrack/BirchSwinnertonDyer/GeodesicFive.lean: geodesicFive_law).

Not asserted: the theorem behind C (Waldspurger; Popa 2006, [memory]); the reading of 5 (P_D/Omega)^2 through the
Birch and Swinnerton-Dyer formula for the twist of 11a1 by D. Record: docs/batches/S48-progress.md, stage 8(c).
"""
import math
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, agm, cosh

mp.dps = 30
tiny = mpf(10) ** -25

# A. sech and theta^2
varpi = pi / agm(1, sqrt(2))
def theta_sq(t):
    return (1 + 2 * sum(exp(-pi * t * n * n) for n in range(1, 14))) ** 2
def sech_sum(t):
    return sum(1 / cosh(pi * n * t) for n in range(-80, 81))
assert abs(sech_sum(1) - theta_sq(1)) < tiny and abs(sech_sum(mpf(7) / 5) - theta_sq(mpf(7) / 5)) < tiny
assert abs(sech_sum(1) - sqrt(2) * varpi / pi) < tiny
print("A. sum_n sech(pi n) = theta(e^-pi)^2 = sqrt(2) varpi / pi =", nstr(sech_sum(1), 20))

# B. secant Dirichlet series (floating point, margin 1e-4)
for r, claim in ((2, -math.pi ** 2 / 3), (6, 2 * math.pi ** 2 / 3)):
    x = math.sqrt(r); tot = 0.0
    for n in range(1, 200001):
        tot += 1.0 / (math.cos(math.pi * ((n * x) % 2.0)) * n * n)
    assert abs(tot - claim) < 1e-4, (r, tot, claim)
    print("B. psi_2(sqrt %d): partial sum to 200000 = %.6f, value %.6f" % (r, tot, claim))

# C. geodesic periods
N = 3200
P = [0] * (N + 1); P[0] = 1
for m in range(1, N + 1):
    for step in (m, 11 * m):
        if step > N: continue
        for _ in range(2):
            for i in range(N, step - 1, -1):
                P[i] -= P[i - step]
a = [0] + P[:N]
assert a[1:8] == [1, -2, -1, 2, 1, 2, -2]
def phi(tau):
    q = exp(2j * pi * tau); s = mpc(0); qn = mpc(1)
    for n in range(1, N + 1):
        qn *= q; s += a[n] * qn / n
        if abs(qn) < mpf(10) ** -32: break
    return s
Om = 10 * phi(mpc(0, 1) / sqrt(11)).real              # Omega = 5 L(f, 1), L(f, 1) = 2 phi(i / sqrt 11)
def per(g):                                           # period of g = (A, B, C, D) in Gamma_0(11), C > 0
    A, B, C, D = g
    assert A * D - B * C == 1 and C % 11 == 0 and C > 0
    return phi(mpc(A, 1) / C) - phi(mpc(-D, 1) / C)
w2 = per((3, 1, 11, 4))
if w2.imag < 0: w2 = -w2
w2 = mpc(w2.real - Om * mp.floor(w2.real / Om), w2.imag)
assert abs(w2.real - Om / 2) < tiny
def coords(z):
    b = z.imag / w2.imag
    return (z.real - b * w2.real) / Om, b
def kron(D, n):                                       # Kronecker symbol (D/n), n >= 1
    res = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0: return 0
        res *= 1 if D % 8 in (1, 7) else -1
    aa = D % n; nn = n; j = 1
    while aa:
        while aa % 2 == 0:
            aa //= 2
            if nn % 8 in (3, 5): j = -j
        aa, nn = nn, aa
        if aa % 4 == 3 and nn % 4 == 3: j = -j
        aa %= nn
    return res * j if nn == 1 else 0
def Ltw(D):
    c = 2 * pi / (D * sqrt(11))
    return 2 * sum(a[n] * kron(D, n) / mpf(n) * exp(-c * n) for n in range(1, N + 1) if kron(D, n))

# (D, least (t, u) with t^2 - D u^2 = 4, norm of the fundamental unit)
CASES = [(5, (3, 1), -1), (12, (4, 1), 1), (37, (146, 24), -1), (53, (51, 7), -1), (56, (30, 4), 1),
         (69, (25, 3), 1), (92, (48, 5), 1), (93, (29, 3), 1), (133, (173, 15), 1), (141, (190, 16), 1),
         (152, (74, 6), 1), (188, (96, 7), 1), (213, (73, 5), 1)]
EXPECT = [1, 1, 1, 2, -2, 3, 1, -1, 2, -2, 2, 2, 1]
found = []
for D, (t, u), unit_norm in CASES:
    assert t * t - D * u * u == 4 and kron(D, 11) == 1
    b = next(b for b in range(0, 44) if (b * b - D) % 44 == 0)
    c = (b * b - D) // 44
    g = ((t - b * u) // 2, -c * u, 11 * u, (t + b * u) // 2)
    p = per(g); x, y = coords(p)
    assert abs(x - mp.nint(x)) < mpf(10) ** -10 and abs(y - mp.nint(y)) < mpf(10) ** -10, (D, x, y)
    m, n = int(mp.nint(x)), int(mp.nint(y))
    if unit_norm == -1:
        assert n == 0
        Ptot = mpf(m)
    else:
        # the second narrow class Q' = [-11, b, -c]; its automorph, with the sign that makes the lower-left entry > 0
        g2 = (-(t - b * u) // 2, -c * u, 11 * u, -(t + b * u) // 2)
        p2 = per(g2)
        assert abs(p2 - p.conjugate()) < mpf(10) ** -10, (D, p, p2)
        Ptot = (p + p2).real / Om
    assert abs(Ptot - mp.nint(Ptot)) < mpf(10) ** -10
    Ptot = int(mp.nint(Ptot))
    S = Ltw(D) * sqrt(D) / Om
    assert abs(S - 5 * Ptot ** 2) < mpf(10) ** -11, (D, S, Ptot)
    found.append(Ptot)
    print("C. D = %3d, Q = [11, %d, %d]: p(Q) = %d Omega + %d omega2; P_D = %d Omega; "
          "L(f x chi_D, 1) sqrt(D) / Omega = %s = 5 * (%d)^2" % (D, b, c, m, n, Ptot, nstr(S, 10), Ptot))
assert found == EXPECT
# D = 5, the case proved in Lean (TauTrack/BirchSwinnertonDyer/GeodesicFive.lean): sqrt(5) L(f x chi_5, 1) = 25 L(f, 1)
L5 = Ltw(5)
assert abs(L5 - mpf("2.838038282044296")) < mpf(10) ** -14 and abs(5 * Om - mpf("6.346046521397767")) < mpf(10) ** -14
assert abs(sqrt(5) * L5 - 25 * (Om / 5)) < mpf(10) ** -25
print("D = 5: L(f x chi_5, 1) = %s; sqrt(5) L(f x chi_5, 1) = 25 L(f, 1) = %s" % (nstr(L5, 16), nstr(5 * Om, 16)))
print("\nall assertions passed")
