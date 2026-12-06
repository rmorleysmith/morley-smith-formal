"""S51 stage 2 (R0): the rank ladder 11a1, 37a1, 389a1, 5077a1 made convergent.

The probe (`rank_ladder_probe.py`) matched the two sides of the Birch-Swinnerton-Dyer formula to 1e-5, limited by
heights taken from nine exact doublings. Here every quantity is computed to more than 25 digits, the root numbers are
read off the functional equation, and each basis is shown to be saturated.

A. Exact invariants. Delta = -11^5, 37, 389, 5077. The torsion of E(Q) injects into E(F_p) at odd good primes: the gcd
   of #E(F_p) over such p < 60 is 5, 1, 1, 1.
B. a_n from point counts (singular point included, so a_p = p + 1 - #E(F_p) at the bad prime too); Hasse's bound.
C. Root numbers from the functional equation. With F(y) = sum a_n exp(-2 pi n y) = f(iy), the Fricke involution gives
   F(1/(t sqrt N)) = w t^2 F(t/sqrt N). At t = 5/4 this holds to 1e-25 with w = (-1)^r and fails with -w; and w = a_N.
D. Leading coefficients. L^(r)(1)/r! = 2 sum (a_n/n) G_r(2 pi n/sqrt N) (Cremona, Algorithms, (2.13.2); valid when
   w = (-1)^r and the lower derivatives vanish), with G_r(x) = sum_{j<=r} c_j (-log x)^(r-j)/(r-j)!
   + sum_{n>=1} (-1)^(n-r) x^n/(n^r n!), c_j the Taylor coefficients of Gamma(1+s) (from the Mellin transform
   Gamma(s)/s^r). The series is checked against the integral, and G_1 against E_1. The same sum at k < r, k = r mod 2,
   is below 1e-25 (389a1, k = 0; 5077a1, k = 1): numerical vanishing, not a proof.
E. Omega = 2 int_{Psi > 0} dx/sqrt(Psi), Psi = 4x^3 + b2 x^2 + 2 b4 x + b6 (TauCeti's real period), by quadrature on
   each real component. For Delta > 0 the two components have equal periods and Omega = 2 pi/AGM(sqrt(e1 - e3),
   sqrt(e1 - e2)).
F. Canonical heights, in the normalisation of the Birch-Swinnerton-Dyer formula: hhat = lim h(2^n P)/4^n,
   h(a/b) = log max(|a|, |b|). For x(Q) = A/B in lowest terms, x(2Q) = F(A, B)/G(A, B) with F, G the doubling forms of
   degree 4, whose resultant is Delta^2. When |Delta| = N is prime, no point of E(Q_N) reduces to the node (if one did,
   moving the node to the origin gives v(a3), v(a4) >= 1 and v(a6) >= 2, hence v(Delta) >= 2), so F(A, B) and G(A, B)
   are coprime, and
       hhat(P) = h(P) + sum_{n >= 0} 4^-(n+1) phi(x(2^n P)),   phi(x) = log(max(|F|, |G|) / max(|A|, |B|)^4),
   a series of real numbers: the orbit of x(P) under the doubling map on the real projective line. Checked: the
   resultant, exactly; coprimality exactly for eight doublings; the first eight terms of the series against the exact
   value h(2^8 P)/4^8; stability under more terms and digits.
G. Saturation. Let m <= phi on the real points (a bound in exact rational arithmetic: on each of 2K intervals of the
   two charts, |p(t) - p(c)| <= radius * sum k |coeff_k| for |t| <= 1). Then hhat >= h + m/3. If the span L of the
   given points were not saturated in E(Q), there would be Q outside L with pQ in L for a prime p; subtracting a point
   of L, pQ = sum c_i P_i with |c_i| <= p/2, so hhat(Q) <= B := (sum sqrt(hhat(P_i)))^2/4 (sqrt(hhat) is a norm). So
   it is enough that every point with hhat <= B lies in L. All points with h <= B' - m/3 are found by search
   (B' = max(B, min hhat(P_i))), and those with hhat <= B are matched against the combinations sum c_i P_i computed
   exactly. Result: each basis is saturated, and the least canonical height of a non-zero point of E(Q) is the least
   one found. (With rank E(Q) = r, a fact not proved here, a saturated set of r independent points is a basis.)
H. The two sides: L^(r)(1)/r! = Omega * R * prod c_p * #Sha / #T^2 to 1e-35, with prod c_p * #Sha / #T^2 = 1/5 for
   11a1 and 1 for the others. Against LMFDB (16 digits) and Buhler-Gross-Zagier (25 digits) for 5077a1.
I. The three points (-3, 0), (-2, 3), (-1, 3) of 5077a1 have regulator 4R to 1e-24: index 2.

mpmath at 50 digits (heights at 90); exact rationals for the points, the search and the bound m.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, log, exp as fexp
from mpmath import (mp, mpf, sqrt, exp, pi, quad, inf, polyroots, findroot, factorial, matrix, det, nstr, agm, euler,
                    zeta, e1 as expint1, log as mlog)

mp.dps = 50
TOL = mpf(10) ** -25

CURVES = [
    # label, [a1, a2, a3, a4, a6], N, rank, points, prod c_p * #Sha / #T^2, Delta, #T
    ("11a1", [0, -1, 1, -10, -20], 11, 0, [], Fraction(1, 5), -11 ** 5, 5),
    ("37a1", [0, 0, 1, -1, 0], 37, 1, [(0, 0)], Fraction(1), 37, 1),
    ("389a1", [0, 1, 1, -2, 0], 389, 2, [(-1, 1), (0, 0)], Fraction(1), 389, 1),
    ("5077a1", [0, 0, 1, -7, 6], 5077, 3, [(-3, 0), (-1, 3), (0, 2)], Fraction(1), 5077, 1),
]

# docs/batches/S51-sources.md §2: LMFDB (read 26 Nov 2026), and Buhler-Gross-Zagier 1985, (8), (9), (14)
LMFDB = {
    "11a1": ("1.2692093042795534", "1", "0.25384186085591068"),
    "37a1": ("5.9869172924639193", "0.051111408239968840", "0.30599977383405230"),
    "389a1": ("4.9804251217101102", "0.15246017794314375", "0.75931650028842677"),
    "5077a1": ("4.1516879830869330", "0.41714355875838397", "1.7318499001193007"),
}
BGZ = ("4.15168798308693304988417568350728", "0.41714355875838396981711954461809", "1.7318499001193006897919750851")


def b_invariants(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def discriminant(a):
    b2, b4, b6, b8 = b_invariants(a)
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def resultant_doubling(a):
    """Res(x^4 - b4 x^2 - 2 b6 x - b8, 4x^3 + b2 x^2 + 2 b4 x + b6), by the Sylvester determinant."""
    b2, b4, b6, b8 = b_invariants(a)
    f, g = [1, 0, -b4, -2 * b6, -b8], [4, b2, 2 * b4, b6]
    rows = [[0] * i + f + [0] * (2 - i) for i in range(3)] + [[0] * i + g + [0] * (3 - i) for i in range(4)]
    M = [[Fraction(v) for v in row] for row in rows]
    d = Fraction(1)
    for i in range(7):
        piv = next(k for k in range(i, 7) if M[k][i] != 0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            d = -d
        d *= M[i][i]
        for k in range(i + 1, 7):
            q = M[k][i] / M[i][i]
            M[k] = [x - q * y for x, y in zip(M[k], M[i])]
    return d


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def count(a, p):
    """#E(F_p), all points of the reduction with the point at infinity."""
    a1, a2, a3, a4, a6 = a
    if p == 2:
        return 1 + sum((y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % 2 == 0
                       for x in range(2) for y in range(2))
    nsq = [0] * p
    for y in range(p):
        nsq[y * y % p] += 1
    return 1 + sum(nsq[((a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x * x + a4 * x + a6)) % p] for x in range(p))


def coefficients(a, N, nmax):
    an = [0] * (nmax + 1)
    an[1] = 1
    ps = primes(nmax)
    ap = {}
    for p in ps:
        ap[p] = p + 1 - count(a, p)
        if N % p:
            assert ap[p] ** 2 <= 4 * p
        else:
            assert ap[p] in (1, -1)
    spf = list(range(nmax + 1))
    for p in ps:
        for m in range(p * p, nmax + 1, p):
            if spf[m] == m:
                spf[m] = p
    for n in range(2, nmax + 1):
        p = spf[n]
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
    return an, ap


# D. G_r
with mp.workdps(160):
    _g, _z2, _z3 = +euler, pi ** 2 / 6, zeta(3)
    GAMMA_TAYLOR = [mpf(1), -_g, _g ** 2 / 2 + _z2 / 2, -_g ** 3 / 6 - _g * _z2 / 2 - _z3 / 3]


def G(r, x):
    if r == 0:
        return exp(-x)
    with mp.workdps(mp.dps + int(x / 2.3) + 20):
        x = mpf(x)
        L = -mlog(x)
        s = sum(GAMMA_TAYLOR[j] * L ** (r - j) / factorial(r - j) for j in range(r + 1))
        term, n, eps = mpf(1), 0, mpf(10) ** (-mp.dps)
        while True:
            n += 1
            term *= x / n
            s += (-1) ** (n - r) * term / mpf(n) ** r
            if n > x and term < eps:
                break
    return +s


def G_integral(r, x):
    U = mlog(150 / x)
    return quad(lambda u: exp(-x * exp(u)) * u ** (r - 1), [0, U / 4, U / 2, U]) / factorial(r - 1)


for x in (mpf(3) / 10, mpf(2), mpf(9)):
    assert abs(G(1, x) / expint1(x) - 1) < mpf(10) ** -40
    for r in (1, 2, 3):
        assert abs(G(r, x) / G_integral(r, x) - 1) < mpf(10) ** -30, (r, x)
print("D0. G_r: the series agrees with the integral (r = 1, 2, 3) to 1e-30 and with E_1 to 1e-40", flush=True)


def Lseries_sum(an, N, k):
    s = sqrt(N)
    nmax = min(len(an) - 1, int(80 * s / (2 * pi)) + 1)
    return 2 * sum(mpf(an[n]) / n * G(k, 2 * pi * n / s) for n in range(1, nmax + 1) if an[n])


def real_period(a):
    """Omega, the periods of the unbounded and the bounded real components of dx/sqrt(Psi), and the real roots."""
    b2, b4, b6, _ = b_invariants(a)
    psi = lambda x: 4 * x ** 3 + b2 * x ** 2 + 2 * b4 * x + b6
    rts = sorted(findroot(psi, mpf(r.real)) for r in polyroots([4, b2, 2 * b4, b6], maxsteps=300, extraprec=300)
                 if abs(r.imag) < mpf(10) ** -30)
    e1 = rts[-1]
    d1 = 12 * e1 ** 2 + 2 * b2 * e1 + 2 * b4
    unbounded = quad(lambda t: 2 / sqrt(d1 + (12 * e1 + b2) * t * t + 4 * t ** 4), [0, 1, 4, 16, inf])
    bounded = None
    if len(rts) == 3:
        e3, e2 = rts[0], rts[1]
        bounded = quad(lambda th: 1 / sqrt(e1 - e3 - (e2 - e3) * mp.sin(th) ** 2), [0, pi / 4, pi / 2])
    return 2 * (unbounded + (bounded or 0)), unbounded, bounded, rts


def add(a, P, Q):
    a1, a2, a3, a4, a6 = a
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
    return (x3, -(lam + a1) * x3 - nu - a3)


def neg(a, P):
    return None if P is None else (P[0], -P[1] - a[0] * P[0] - a[2])


def mul(a, n, P):
    if n < 0:
        return mul(a, -n, neg(a, P))
    R = None
    while n:
        if n & 1:
            R = add(a, R, P)
        P = add(a, P, P)
        n >>= 1
    return R


def on_curve(a, P):
    a1, a2, a3, a4, a6 = a
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def doubling_forms(a, A, B):
    b2, b4, b6, b8 = b_invariants(a)
    A2, B2 = A * A, B * B
    return (A2 * A2 - b4 * A2 * B2 - 2 * b6 * A * B * B2 - b8 * B2 * B2,
            4 * A * A2 * B + b2 * A2 * B2 + 2 * b4 * A * B * B2 + b6 * B2 * B2)


def hhat(a, P, terms=70, dps=90):
    """h(P) + sum_{n < terms} 4^-(n+1) phi(x(2^n P)): valid when F(A, B), G(A, B) are coprime along the orbit."""
    x = Fraction(P[0])
    A, B = x.numerator, x.denominator
    with mp.workdps(dps):
        h0 = mlog(max(abs(A), abs(B)))
        m0 = max(abs(A), abs(B))
        u, v = mpf(A) / m0, mpf(B) / m0
        s, w = mpf(0), mpf(1)
        for _ in range(terms):
            Fv, Gv = doubling_forms(a, u, v)
            m = max(abs(Fv), abs(Gv))
            w /= 4
            s += w * mlog(m)
            u, v = Fv / m, Gv / m
        val = h0 + s
    return +val


def naive_height(a, P, n):
    """h(2^n P)/4^n exactly (up to the final logarithm), asserting that the doubling forms stay coprime."""
    x = Fraction(P[0])
    A, B = x.numerator, x.denominator
    for _ in range(n):
        A, B = doubling_forms(a, A, B)
        assert gcd(A, B) == 1
    return mlog(max(abs(A), abs(B))) / 4 ** n


def gram(a, pts):
    P = [(Fraction(x), Fraction(y)) for x, y in pts]
    for Q in P:
        assert on_curve(a, Q)
    r = len(P)
    h = [hhat(a, Q) for Q in P]
    M = matrix(r, r)
    for i in range(r):
        for j in range(r):
            M[i, j] = h[i] if i == j else (hhat(a, add(a, P[i], P[j])) - h[i] - h[j]) / 2
    return M, h


def phi_bounds(a, K=20000):
    """Bounds m <= phi <= M on the real points (exact rationals; the two charts x = t and x = 1/t, |t| <= 1)."""
    b2, b4, b6, b8 = b_invariants(a)
    charts = [([-b8, -2 * b6, -b4, 0, 1], [b6, 2 * b4, b2, 4, 0]),
              ([1, 0, -b4, -2 * b6, -b8], [0, 4, b2, 2 * b4, b6])]
    lo, hi = None, None
    rad = Fraction(1, K)
    for Fc, Gc in charts:
        DF = sum(k * abs(c) for k, c in enumerate(Fc))
        DG = sum(k * abs(c) for k, c in enumerate(Gc))
        for i in range(K):
            c = Fraction(2 * i + 1, K) - 1
            pw = [c ** k for k in range(5)]
            fv = sum(co * p for co, p in zip(Fc, pw))
            gv = sum(co * p for co, p in zip(Gc, pw))
            if gv + rad * DG < 0:
                continue  # Psi < 0 on the whole interval: no real point above it
            low = max(abs(fv) - rad * DF, abs(gv) - rad * DG)
            assert low > 0, (i, c)
            up = max(abs(fv) + rad * DF, abs(gv) + rad * DG)
            lo = low if lo is None or low < lo else lo
            hi = up if hi is None or up > hi else hi
    return log(lo) - 1e-9, log(hi) + 1e-9


def search(a, H):
    """All affine rational points with x = A/c^2, max(|A|, c^2) <= H, up to sign: a dict x -> y."""
    a1, a2, a3, a4, a6 = a
    found = {}
    for c in range(1, isqrt(H) + 1):
        for A in range(-H, H + 1):
            if gcd(A, c) != 1:
                continue
            lin = a1 * A * c + a3 * c ** 3
            D = lin * lin + 4 * (A ** 3 + a2 * A * A * c * c + a4 * A * c ** 4 + a6 * c ** 6)
            if D < 0:
                continue
            s = isqrt(D)
            if s * s == D:
                P = (Fraction(A, c * c), Fraction(-lin + s, 2 * c ** 3))
                assert on_curve(a, P)
                found[P[0]] = P[1]
    return found


results = {}
for label, a, N, r, pts, rest, Delta, T in CURVES:
    # A
    assert discriminant(a) == Delta
    assert resultant_doubling(a) == Delta ** 2
    g = 0
    for p in primes(60):
        if p > 2 and N % p:
            g = gcd(g, count(a, p))
    assert g == T
    # B
    nmax = int(14.5 * N ** 0.5) + 20
    an, ap = coefficients(a, N, nmax)
    # C
    w = (-1) ** r
    aN = N + 1 - count(a, N)
    assert aN == w
    t, s = mpf(5) / 4, sqrt(N)
    Fy = lambda y: sum(an[n] * exp(-2 * pi * n * y) for n in range(1, nmax + 1) if an[n])
    lhs, rhs = Fy(1 / (t * s)), t * t * Fy(t / s)
    assert abs(lhs) > mpf(10) ** -6
    assert abs(lhs - w * rhs) < TOL * abs(lhs), (label, lhs, rhs)
    assert abs(lhs + w * rhs) > abs(lhs)
    print("A-C. %s: Delta = %d, torsion bound %d, a_%d = %d = w; F(1/(t sqrt N)) = w t^2 F(t/sqrt N) to %s (t = 5/4)"
          % (label, Delta, g, N, aN, nstr(abs(lhs - w * rhs) / abs(lhs), 2)), flush=True)
    # D
    for k in range(r):
        if (k - r) % 2 == 0:
            v = Lseries_sum(an, N, k)
            assert abs(v) < TOL, (label, k, v)
            print("D. %s: the series at k = %d is %s (the zero not forced by the sign)" % (label, k, nstr(v, 3)),
                  flush=True)
    lead = Lseries_sum(an, N, r)
    assert abs(lead) > mpf(10) ** -3
    # E
    Om, unb, bdd, rts = real_period(a)
    if bdd is not None:
        assert abs(unb / bdd - 1) < mpf(10) ** -35
        e3, e2, e1 = rts
        assert abs(Om / (2 * pi / agm(sqrt(e1 - e3), sqrt(e1 - e2))) - 1) < mpf(10) ** -35
        print("E. %s: Omega = %s; the two real components have equal periods; Omega = 2 pi/AGM" % (label, nstr(Om, 30)),
              flush=True)
    else:
        print("E. %s: Omega = %s (one real component)" % (label, nstr(Om, 30)), flush=True)
    # F
    R, B = mpf(1), None
    if r:
        P = [(Fraction(x), Fraction(y)) for x, y in pts]
        for Q in P:
            nv = naive_height(a, Q, 8)
            hv = hhat(a, Q)
            assert abs(hv - hhat(a, Q, terms=90, dps=130)) < mpf(10) ** -40
            assert abs(hv - nv) < mpf(10) ** -4          # the tail of the series after 8 terms: at most max|phi|/(3 * 4^8)
            hv8 = hhat(a, Q, terms=8)
            assert abs(hv8 - nv) < mpf(10) ** -45        # the first 8 terms of the series are h(2^8 P)/4^8 exactly
        M, h = gram(a, pts)
        R = det(M)
        assert R > mpf(10) ** -3
        print("F. %s: hhat = %s; R = %s" % (label, ", ".join(nstr(v, 28) for v in h), nstr(R, 28)), flush=True)
        # G
        m, Mx = phi_bounds(a)
        B = float(sum(sqrt(v) for v in h) ** 2 / 4) + 1e-9
        Bs = max(B, float(min(h)) + 1e-9)
        H = int(fexp(Bs - m / 3)) + 1
        found = search(a, H)
        Minv = M ** -1
        box = [int(float(sqrt(mpf(B) * Minv[i, i])) + 1e-9) + 1 for i in range(r)]
        span = {}
        for c in product(*[range(-k, k + 1) for k in box]):
            Q = None
            for ci, Pi in zip(c, P):
                Q = add(a, Q, mul(a, ci, Pi))
            if Q is not None:
                span.setdefault(Q[0], c)
        small = {x: hhat(a, (x, y), terms=40, dps=40) for x, y in found.items()}
        below = sorted((float(v), x) for x, v in small.items() if v <= B)
        for v, x in below:
            assert x in span, (label, x, v)
        mn = min(small.values())
        assert abs(mn - min(h)) < mpf(10) ** -30 or mn < min(h)
        for x, v in small.items():   # the bounds on hhat - h, on the points found
            hx = log(max(abs(x.numerator), x.denominator))
            assert m / 3 - 1e-9 <= float(v) - hx <= Mx / 3 + 1e-9
        print("G. %s: %.4f <= phi <= %.4f on the real points, so %.4f <= hhat - h <= %.4f; B = %.6f; search to H = %d"
              " finds %d values of x, %d with hhat <= B, all in the span (coefficients up to %s): saturated. Least"
              " height of a non-zero point: %s" % (label, m, Mx, m / 3, Mx / 3, B, H, len(found), len(below), box,
                                                   nstr(mn, 25)), flush=True)
    # H
    rhs = Om * R * mpf(rest.numerator) / rest.denominator
    rel = abs(lead / rhs - 1)
    assert rel < mpf(10) ** -35, (label, lead, rhs)
    lm = LMFDB[label]
    for mine, theirs in zip((Om, R, lead), lm):
        assert abs(mine / mpf(theirs) - 1) < mpf(10) ** -15, (label, mine, theirs)
    print("H. %s (rank %d): L^(%d)(1)/%d! = %s; Omega * R * %s = %s; relative difference %s; LMFDB agrees to 1e-15"
          % (label, r, r, r, nstr(lead, 30), rest, nstr(rhs, 30), nstr(rel, 2)), flush=True)
    results[label] = (Om, R, lead)

Om, R, lead = results["5077a1"]
for mine, theirs in zip((Om, R, lead), BGZ):
    assert abs(mine / mpf(theirs) - 1) < TOL, (mine, theirs)
print("H. 5077a1: Omega, R and L'''(1)/3! agree with Buhler-Gross-Zagier (8), (9), (14) to 1e-25", flush=True)

# I
a5077 = CURVES[3][1]
M2, _ = gram(a5077, [(-3, 0), (-2, 3), (-1, 3)])
assert abs(det(M2) / R - 4) < mpf(10) ** -24
print("I. 5077a1: R((-3, 0), (-2, 3), (-1, 3)) = 4 R to 1e-24: index 2", flush=True)
print("all assertions passed")
