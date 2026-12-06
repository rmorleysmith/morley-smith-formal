"""The rank ladder 11a1, 37a1, 389a1, 5077a1 (ranks 0, 1, 2, 3; prime conductors): the probe for S51.

The June 2026 corpus (`bsd.py`, audited in the public repository fugue, `02-threads/number-theory.md` §4.8) built L(E, s) from point
counts and detected the analytic ranks; the Fugue audit printed the leading coefficients. June had no heights or
regulators. This probe repeats the L-side, and checks the leading coefficient against the other side of the Birch–Swinnerton-Dyer formula, which for these four curves is Omega * R * prod c_p * #Sha / #T^2
with prod c_p = 1, #Sha = 1, #T = 1 except 11a1 (c_11 = 5, #T = 5).

Asserts:
A. a_n from point counts (all points of the reduction, singular point included: then a_p = p + 1 - #E(F_p) holds at
   the bad prime too); Hasse's bound at every good prime.
B. The analytic ranks. With L^(k)(E, 1) = 2 k! sum_n (a_n/n) G_k(2 pi n/sqrt N), G_0(x) = e^-x,
   G_k(x) = (1/(k-1)!) int_0^oo exp(-x e^u) u^(k-1) du (Cremona, Algorithms, §2.13; valid for w = (-1)^k), the values
   at k < r of the right parity vanish to 1e-20 (for 389a1, k = 0: the zero not forced by the sign; for 5077a1, k = 1),
   and the value at k = r does not.
C. Omega from TauCeti's definition, 2 * int_{Psi2Sq > 0} dx / sqrt(Psi2Sq), over both real components when Delta > 0.
D. The regulator det <P_i, P_j> of the given points, with the canonical height h(P) = lim h_x(2^n P)/4^n,
   h_x(a/b) = log max(|a|, |b|), at n = 9 (error of order 4^-9 = 4e-6), and <P, Q> = (h(P + Q) - h(P) - h(Q))/2.
   (This is the normalisation of the Birch-Swinnerton-Dyer formula: it matches at 37a1 to 1e-9.)
E. BSD: L^(r)(E, 1)/r! = Omega * R * prod c_p * #Sha / #T^2 to relative 1e-5 (limited by D).
F. The regulator detects the index: three points of 5077a1 that span a subgroup of index 2 give 4 times R.

mpmath at 30 digits for B and C; exact rationals for the points; floats for the logarithms in D.
"""

from fractions import Fraction
from math import log, isqrt
from mpmath import mp, mpf, sqrt, exp, pi, quad, inf, polyroots, findroot, factorial, matrix, det, nstr

mp.dps = 30

CURVES = [
    # label, [a1, a2, a3, a4, a6], N, rank, points, (prod c_p * #Sha / #T^2)
    ("11a1", [0, -1, 1, -10, -20], 11, 0, [], Fraction(5, 25)),
    ("37a1", [0, 0, 1, -1, 0], 37, 1, [(0, 0)], Fraction(1)),
    ("389a1", [0, 1, 1, -2, 0], 389, 2, [(-1, 1), (0, 0)], Fraction(1)),
    ("5077a1", [0, 0, 1, -7, 6], 5077, 3, [(-3, 0), (-1, 3), (0, 2)], Fraction(1)),
]


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def count(a, p):
    a1, a2, a3, a4, a6 = a
    c = 1
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0:
                c += 1
    return c


def coefficients(a, N, nmax):
    an = [0] * (nmax + 1)
    an[1] = 1
    ap = {}
    for p in primes(nmax):
        ap[p] = p + 1 - count(a, p)
        if N % p:
            assert ap[p] ** 2 <= 4 * p
        else:
            assert ap[p] in (1, -1)
    for n in range(2, nmax + 1):
        m, p = n, None
        for q in primes(isqrt(n) + 1) + [n]:
            if m % q == 0:
                p = q
                break
        k, m = 0, n
        while m % p == 0:
            m //= p
            k += 1
        pk = p ** k
        if m > 1:
            an[n] = an[pk] * an[m]
        elif k == 1:
            an[n] = ap[p]
        elif N % p:
            an[n] = ap[p] * an[pk // p] - p * an[pk // (p * p)]
        else:
            an[n] = ap[p] ** k
    return an


def G(k, x):
    if k == 0:
        return exp(-x)
    # the integrand is below e^-120 once x e^u > 120; cut there (an infinite range makes mpmath evaluate exp of
    # astronomically large arguments)
    if x > 120:
        return mpf(0)
    U = mp.log(120 / x)
    return quad(lambda u: exp(-x * exp(u)) * u ** (k - 1), [0, U / 2, U]) / factorial(k - 1)


def Lderiv(an, N, k):
    s = sqrt(N)
    return 2 * factorial(k) * sum(mpf(an[n]) / n * G(k, 2 * pi * n / s) for n in range(1, len(an)) if an[n])


def real_period(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    psi = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
    rts = sorted(findroot(psi, mpf(r.real)) for r in polyroots([4, b2, 2 * b4, b6], maxsteps=200, extraprec=200)
                 if abs(r.imag) < mpf(10) ** -20)
    e1 = rts[-1]
    d1 = 12 * e1 ** 2 + 2 * b2 * e1 + 2 * b4
    total = quad(lambda t: 2 / sqrt(d1 + (12 * e1 + b2) * t * t + 4 * t ** 4), [0, 1, 4, inf])
    if len(rts) == 3:
        e3, e2 = rts[0], rts[1]
        # x = e3 + (e2 - e3) sin^2 th on (e3, e2): dx / sqrt(Psi) = d th / sqrt(e1 - x)
        total += quad(lambda th: 1 / sqrt(e1 - e3 - (e2 - e3) * mp.sin(th) ** 2), [0, pi / 2])
    return 2 * total, len(rts)


def add(a, P, Q):
    a1, a2, a3, a4, a6 = [Fraction(c) for c in a]
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def on_curve(a, P):
    a1, a2, a3, a4, a6 = a
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def logH(q):
    q = Fraction(q)
    m = max(abs(q.numerator), q.denominator)
    return log(m) if m < 2 ** 1000 else (m.bit_length() - 1000) * log(2) + log(m >> (m.bit_length() - 1000))


def hhat(a, P, N, n=9):
    """h_x(2^n P)/4^n, doubling x = A/B in integers. The resultant of the two doubling forms is Delta^2 = N^2 here
    (Delta = +-N for these curves), so a common factor of the new pair is a power of N; it is divided out."""
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    x = Fraction(P[0])
    A, B = x.numerator, x.denominator
    for _ in range(n):
        A2, B2 = A * A, B * B
        X = A2 * A2 - b4 * A2 * B2 - 2 * b6 * A * B * B2 - b8 * B2 * B2
        Z = 4 * A * A2 * B + b2 * A2 * B2 + 2 * b4 * A * B * B2 + b6 * B2 * B2
        while X % N == 0 and Z % N == 0:
            X //= N
            Z //= N
        A, B = X, Z
    m = max(abs(A), abs(B))
    lm = (m.bit_length() - 900) * log(2) + log(m >> (m.bit_length() - 900)) if m.bit_length() > 900 else log(m)
    return lm / 4 ** n


def regulator(a, N, pts):
    P = [(Fraction(x), Fraction(y)) for x, y in pts]
    for Q in P:
        assert on_curve(a, Q)
    r = len(P)
    h = [hhat(a, Q, N) for Q in P]
    M = matrix(r, r)
    for i in range(r):
        for j in range(r):
            M[i, j] = h[i] if i == j else (hhat(a, add(a, P[i], P[j]), N) - h[i] - h[j]) / 2
    return det(M) if r else mpf(1)


for label, a, N, r, pts, rest in CURVES:
    nmax = int(9 * N ** 0.5) + 12
    an = coefficients(a, N, nmax)
    for k in range(r):
        if (k - r) % 2 == 0:
            v = Lderiv(an, N, k)
            assert abs(v) < mpf(10) ** -20, (label, k, v)
            print("B. %s: L^(%d)(E, 1) = %s (not forced by the sign)" % (label, k, nstr(v, 3)), flush=True)
    lead = Lderiv(an, N, r) / factorial(r)
    assert abs(lead) > mpf(10) ** -3
    Om, nreal = real_period(a)
    R = regulator(a, N, pts)
    rhs = Om * R * mpf(rest.numerator) / rest.denominator
    rel = abs(lead / rhs - 1)
    assert rel < mpf(10) ** -5, (label, lead, rhs)
    print("E. %s (rank %d, %d real roots): L^(%d)(1)/%d! = %s; Omega = %s, R = %s, Omega*R*%s = %s; rel. diff %s"
          % (label, r, nreal, r, r, nstr(lead, 15), nstr(Om, 15), nstr(R, 10), rest, nstr(rhs, 10), nstr(rel, 2)), flush=True)

# F. Index. The three points (-3, 0), (-2, 3), (-1, 3) of 5077a1 span a subgroup of index 2: their regulator is
# 4 = 2^2 times the regulator of a basis.
a5077 = CURVES[3][1]
R_basis = regulator(a5077, 5077, CURVES[3][4])
R_sub = regulator(a5077, 5077, [(-3, 0), (-2, 3), (-1, 3)])
assert abs(R_sub / R_basis - 4) < mpf(10) ** -4
print("F. 5077a1: R((-3, 0), (-2, 3), (-1, 3)) / R(basis) = %s: those three points span a subgroup of index 2"
      % nstr(R_sub / R_basis, 8))
