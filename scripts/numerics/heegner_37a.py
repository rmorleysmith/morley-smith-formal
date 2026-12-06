r"""Heegner points on 37a1 as multiples of (0, 0) (S48 stage 8(b), 26 Nov 2026). Needs mpmath.

E = 37a1 : y^2 + y = x^3 - x, of rank 1 with generator P0 = (0, 0) and no torsion. Its newform f = sum a_n q^n has
a_p = p + 1 - #E(F_p). phi(tau) = sum (a_n / n) q^n is the modular parametrisation X_0(37) -> C/Lambda = E(C), with
x = wp(z), 2y + 1 = wp'(z) (g_2 = 4, g_3 = -1).

For d > 0 with -d a square modulo 148 (37 split or ramified), the Heegner points are tau = (-b + sqrt(-d)) / (2a) for
forms [a, b, c] of discriminant -d with 37 | a and b = beta (mod 74), one for each of the h(-d) classes. Zagier: the
point P_d defined by u P_d = sum_j phi(tau_j) (u = 3, 2 for d = 3, 4, else 1) is rational: P_d = b(d) P0.

Asserts (30 digits):
A. The lattice. Lambda_E = Z w1 + Z w2 from the curve (w1 = 2.99345864623..., w2 = 2.45138938198... i, by the AGM).
   The periods of f along eight elements of Gamma_0(37) lie in Lambda_E and generate it (Manin constant 1, [S]).
B. For the 38 values of d <= 150: the sum over the classes of primitive forms is u n P0 for an integer
   n = b_prim(d), found by comparing with exact multiples of P0 (error below 1e-18); both choices +-beta give the
   same point. The global sign is fixed by b(3) = 1. Then
       b(d) = sum over c^2 | d of b_prim(d / c^2),   halved when 37 | d:
   all forms of discriminant -d count, primitive or not, and a pair {tau, w_37 tau} counts once (phi factors through
   X_0(37)/w_37 = E, and for 37 | d the involution permutes the Heegner points of one class set). Both tables are
   printed.
C. Zagier's values ([source, P, OCR]): b(67) = 6, b(83) = -1, b(148) = -3. (6 P0 = (6, 14).)
D. The Hecke relation of weight 3/2 ([memory]) for p = 2, 3 and every n in the table with p^2 n <= 150:
       b(p^2 n) = (a_p - chi_{-n}(p)) b(n) - p b(n / p^2)      (b = 0 outside the table).
E. The Birch and Swinnerton-Dyer formula for 37a1 with Sha = 1: L'(E, 1) = 2 w1 hhat(P0), to 1e-20.
F. **Gross-Zagier and Waldspurger**: for the fundamental -d <= 150 prime to 37,
       L'(E, 1) L(E_{-d}, 1) sqrt(d) = 4 Area(C / Lambda_E) b(d)^2 hhat(P0),      Area = w1 |w2|,
   to 1e-15 relative (and L(E_{-d}, 1) = 0 to 1e-18 when b(d) = 0). This is the identity of stage 8(a) in a form free
   of the modular degree: there Area = Omega Im(omega2) = 4 pi^2 (f, f). Here deg(phi) = 2 ([S]) and
   4 pi^2 (f, f) = 2 Area; the 2 cancels against the passage from the Jacobian to the curve ([hand]).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, e1, agm, nstr, findroot

mp.dps = 34
N = 9000

# --- a_n of 37a1 by point counts
def a_prime(p):
    if p == 2:
        cnt = 1 + sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3 + x) % 2 == 0)
        return 3 - cnt
    qr = [0] * p
    for t in range(1, p):
        qr[t * t % p] = 1
    cnt = 1
    for x in range(p):
        dsc = (1 + 4 * (x ** 3 - x)) % p               # y^2 + y = r has 1 + legendre(1 + 4r) solutions
        cnt += 1 if dsc == 0 else (2 if qr[dsc] else 0)
    return p + 1 - cnt
sieve = bytearray([1]) * (N + 1); sieve[0:2] = b"\x00\x00"
for i in range(2, isqrt(N) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [i for i in range(N + 1) if sieve[i]]
a = [0] * (N + 1); a[1] = 1
ap = {p: a_prime(p) for p in primes}
assert [ap[p] for p in (2, 3, 5, 7, 11, 13, 37)] == [-2, -3, -2, -1, -5, -2, -1]
for p in primes:                                         # prime powers
    pk, prev, cur = p, 1, ap[p]
    while pk <= N:
        a[pk] = cur
        nxt = ap[p] * cur - (0 if p == 37 else p) * prev
        prev, cur = cur, nxt
        pk *= p
for n in range(2, N + 1):                                # multiplicativity
    if a[n] == 0 and not sieve[n]:
        m = n; p = next(q for q in primes if m % q == 0)
        pk = 1
        while m % p == 0:
            m //= p; pk *= p
        if m > 1:
            a[n] = a[pk] * a[m]
assert a[1:13] == [1, -2, -3, 2, -2, 6, -1, 0, 6, 4, -5, -6]

def phi(tau):
    q = exp(2j * pi * tau)
    assert abs(q) ** N < mpf(10) ** -24, abs(q)
    s = mpc(0); qn = mpc(1)
    for n in range(1, N + 1):
        qn *= q
        if a[n]:
            s += a[n] * qn / n
        if abs(qn) < mpf(10) ** -40:
            break
    return s

# --- A. the lattice of the curve
roots = sorted([findroot(lambda t: 4 * t ** 3 - 4 * t + 1, t0) for t0 in (-1.1, 0.27, 0.84)], reverse=True)
e1r, e2r, e3r = roots
w1 = pi / agm(sqrt(e1r - e3r), sqrt(e1r - e2r))
w2i = pi / agm(sqrt(e1r - e3r), sqrt(e2r - e3r))          # w2 = i * w2i
assert abs(w1 - mpf("2.99345864623196")) < mpf(10) ** -13 and abs(w2i - mpf("2.45138938198679")) < mpf(10) ** -13
def coords(z):
    return z.real / w1, z.imag / w2i
vecs = []
for (A, B, C, D) in [(19, 1, 37, 2), (25, 2, 37, 3), (28, 3, 37, 4), (15, 2, 37, 5), (31, 5, 37, 6), (16, 3, 37, 7),
                     (14, 3, 37, 8), (33, 8, 37, 9)]:
    assert A * D - B * C == 1
    per = phi(mpc(A, 1) / C) - phi(mpc(-D, 1) / C)
    m1, m2 = coords(per)
    assert abs(m1 - mp.nint(m1)) < mpf(10) ** -20 and abs(m2 - mp.nint(m2)) < mpf(10) ** -20, (m1, m2)
    vecs.append((int(mp.nint(m1)), int(mp.nint(m2))))
g = 0
for i in range(len(vecs)):
    for j in range(i + 1, len(vecs)):
        g = gcd(g, abs(vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0]))
assert g == 1, vecs
print("A. Lambda_E = Z w1 + Z w2, w1 = %s, w2 = %s i; periods of f: %s (they generate)" % (nstr(w1, 20), nstr(w2i, 20), vecs))

# --- Weierstrass functions for the lattice (w1, i w2i)
qL = exp(-2 * pi * w2i / w1)
def point(z):
    z = mpc(z.real - w1 * mp.floor(z.real / w1 + mpf(1) / 2), z.imag - w2i * mp.floor(z.imag / w2i + mpf(1) / 2))
    u = exp(2j * pi * z / w1); c = 2j * pi / w1
    s = mpf(1) / 12 + u / (1 - u) ** 2; dd = u * (1 + u) / (1 - u) ** 3
    qn = mpf(1)
    for n in range(1, 40):
        qn *= qL
        s += qn * u / (1 - qn * u) ** 2 + (qn / u) / (1 - qn / u) ** 2 - 2 * qn / (1 - qn) ** 2
        dd += qn * u * (1 + qn * u) / (1 - qn * u) ** 3 - (qn / u) * (1 + qn / u) / (1 - qn / u) ** 3
    return c ** 2 * s, (c ** 3 * dd - 1) / 2

# --- exact multiples of P0 on y^2 + y = x^3 - x
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 + 1 == 0:
            return None
        lam = (3 * x1 * x1 - 1) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return x3, -lam * (x3 - x1) - y1 - 1
MULT = {}
Pn = None
for n in range(1, 31):
    Pn = add(Pn, (Fr(0), Fr(0)))
    MULT[n] = Pn
    MULT[-n] = (Pn[0], -Pn[1] - 1)
assert MULT[6] == (Fr(6), Fr(14))                        # 6 P0 = (6, 14)

def identify(z):
    """the integer n with point(z) = n P0 (None if z is a lattice point: n = 0)"""
    m1, m2 = coords(z)
    if abs(m1 - mp.nint(m1)) < mpf(10) ** -18 and abs(m2 - mp.nint(m2)) < mpf(10) ** -18:
        return 0
    x, y = point(z)
    hits = [n for n, (X, Y) in MULT.items()
            if abs(x - mpf(X.numerator) / X.denominator) < mpf(10) ** -18 * max(1, abs(x))
            and abs(y - mpf(Y.numerator) / Y.denominator) < mpf(10) ** -18 * max(1, abs(y))]
    assert len(hits) == 1, (z, x, y, hits)
    return hits[0]

# --- forms and Heegner points
def reduced_forms(D):
    out = []
    A = 1
    while 3 * A * A <= -D:
        for B in range(-A + 1, A + 1):
            if (B * B - D) % (4 * A) == 0:
                C = (B * B - D) // (4 * A)
                if C >= A and gcd(gcd(A, abs(B)), C) == 1 and not (A == C and B < 0):
                    out.append((A, B, C))
        A += 1
    return out

def egcd(x, y):
    if y == 0:
        return (1, 0, x)
    u, v, gg = egcd(y, x % y)
    return (v, u - (x // y) * v, gg)

def heegner_taus(d, beta):
    D = -d
    taus = []
    for (A, B, C) in reduced_forms(D):
        best = None
        for al in range(-60, 61):
            for ga in range(0, 61):
                if gcd(abs(al), ga) != 1:
                    continue
                val = A * al * al + B * al * ga + C * ga * ga
                if val % 37:
                    continue
                be0, de0, _ = egcd(al, ga)                 # al * be0 + ga * de0 = 1: second column (-de0, be0)
                b2, d2 = -de0, be0
                assert al * d2 - b2 * ga == 1
                bb = 2 * A * al * b2 + B * (al * d2 + b2 * ga) + 2 * C * ga * d2
                if (bb - beta) % 74 == 0 and (best is None or val < best[0]):
                    best = (val, bb)
        assert best is not None, (d, A, B, C)
        taus.append(mpc(-best[1], sqrt(d)) / (2 * best[0]))
    return taus

def kron(D, n):
    """Kronecker symbol (D / n) for a discriminant D and n >= 1"""
    if gcd(D, n) != 1:
        return 0
    s = 1; m = n
    while m % 2 == 0:
        m //= 2
        s *= 1 if D % 8 == 1 else -1
    aa, bb, t = D % m, m, 1
    while aa:
        while aa % 2 == 0:
            aa //= 2
            if bb % 8 in (3, 5):
                t = -t
        aa, bb = bb, aa
        if aa % 4 == 3 and bb % 4 == 3:
            t = -t
        aa %= bb
    return s * t if bb == 1 else 0

def is_fundamental(D):
    if D % 4 == 1:
        m = abs(D)
    elif D % 16 in (8, 12):
        m = abs(D) // 4
    else:
        return False
    return all(m % (p * p) for p in range(2, isqrt(m) + 1))

ds = [d for d in range(3, 151) if (-d) % 4 in (0, 1) and any((r * r + d) % 148 == 0 for r in range(74))]
raw = {}
for d in ds:
    betas = sorted(r for r in range(74) if (r * r + d) % 148 == 0)
    vals = []
    for beta in {betas[0], (-betas[0]) % 74}:
        S = sum(phi(t) for t in heegner_taus(d, beta))
        vals.append(identify(S))
    assert len(set(vals)) == 1, (d, vals)                # both signs of beta give the same point
    u = 3 if d == 3 else (2 if d == 4 else 1)
    assert vals[0] % u == 0, (d, vals)
    raw[d] = vals[0] // u
sign = 1 if raw[3] == 1 else -1
assert raw[3] * sign == 1
bprim = {d: sign * raw[d] for d in ds}
print("B. b_prim(d), the point of the order of discriminant -d, for the %d values of d <= 150 (sign: b(3) = 1):" % len(ds))
print("   " + ", ".join("%d: %d" % (d, bprim[d]) for d in ds))
# Zagier's P_d: all forms of discriminant -d, primitive or not (c^2 | d), and each pair {tau, w_37 tau} once
# (phi factors through X_0(37)/w_37 = E; for 37 | d the involution permutes the points of one class set)
b = {}
for d in ds:
    tot = Fr(0)
    for c in range(1, isqrt(d) + 1):
        if d % (c * c) == 0 and d // (c * c) in bprim:
            tot += bprim[d // (c * c)]
    if d % 37 == 0:
        tot /= 2
    assert tot.denominator == 1, (d, tot)
    b[d] = int(tot)
print("   b(d) = sum over c^2 | d of b_prim(d/c^2), halved when 37 | d:")
print("   " + ", ".join("%d: %d" % (d, b[d]) for d in ds))
assert b[67] == 6 and b[83] == -1 and b[148] == -3                                     # C
print("C. b(67) = 6, b(83) = -1, b(148) = -3 (Zagier)")
checked = 0
for n in ds:
    for p in (2, 3):
        m = n * p * p
        if m <= 150:
            lower = b.get(n // (p * p), 0) if n % (p * p) == 0 else 0
            assert b.get(m, 0) == (ap[p] - kron(-n, p)) * b[n] - p * lower, (n, p)       # D
            checked += 1
print("D. the Hecke relation b(p^2 n) = (a_p - chi_{-n}(p)) b(n) - p b(n/p^2), p = 2, 3: %d cases" % checked)

# --- heights and L-values
def hhat(coefs, x, K=60):
    a2, a4, a6 = coefs
    b2, b4, b6 = 4 * a2, 2 * a4, 4 * a6
    b8 = 4 * a2 * a6 - a4 * a4
    Phi = lambda A, Dn: A ** 4 - b4 * A * A * Dn * Dn - 2 * b6 * A * Dn ** 3 - b8 * Dn ** 4
    Psi = lambda A, Dn: 4 * A ** 3 * Dn + b2 * A * A * Dn * Dn + 2 * b4 * A * Dn ** 3 + b6 * Dn ** 4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    A0, D0 = x.numerator, x.denominator
    tot = log(mpf(max(abs(A0), abs(D0))))
    A, Dn = mpf(A0), mpf(D0)
    arch = []
    for k in range(K):
        mx = max(abs(A), abs(Dn)); A, Dn = A / mx, Dn / mx
        f1, f2 = Phi(A, Dn), Psi(A, Dn)
        arch.append(log(max(abs(f1), abs(f2))))
        A, Dn = f1, f2
    non = [mpf(0)] * K
    m = abs(2 * disc); ps = []; p = 2
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        ps.append(m)
    for p in ps:
        mod = p ** (6 * K + 40)
        A, Dn = A0 % mod, D0 % mod
        for k in range(K):
            f1, f2 = Phi(A, Dn) % mod, Psi(A, Dn) % mod
            while f1 % p == 0 and f2 % p == 0:
                assert mod > p ** 8
                f1 //= p; f2 //= p; mod //= p
                non[k] += log(mpf(p))
            A, Dn = f1 % mod, f2 % mod
    return tot + sum((arch[k] - non[k]) / mpf(4) ** (k + 1) for k in range(K))

h0 = hhat((0, -16, 16), Fr(0))                           # Y^2 = X^3 - 16 X + 16, X = 4x: P0 = (0, 4)
assert abs(h0 - mpf("0.0511114082399688")) < mpf(10) ** -15
Lp = 2 * sum(a[n] / mpf(n) * e1(2 * pi * n / sqrt(37)) for n in range(1, 400) if a[n])
assert abs(Lp - 2 * w1 * h0) < mpf(10) ** -20, (Lp, 2 * w1 * h0)                         # E
print("E. hhat(P0) = %s, L'(E, 1) = %s = 2 w1 hhat(P0)" % (nstr(h0, 22), nstr(Lp, 22)))

def L_twist(D):
    c = 2 * pi / (abs(D) * sqrt(37))
    assert exp(-c * N) < mpf(10) ** -20
    return 2 * sum(kron(D, n) * a[n] / mpf(n) * exp(-c * n) for n in range(1, N + 1) if a[n] and kron(D, n))

cnt = 0
for d in ds:
    if is_fundamental(-d) and d % 37:
        Ld = L_twist(-d)
        rhs = 4 * w1 * w2i * b[d] ** 2 * h0
        lhs = Lp * Ld * sqrt(d)
        if b[d] == 0:
            assert abs(Ld) < mpf(10) ** -18, (d, Ld)
        else:
            assert abs(lhs / rhs - 1) < mpf(10) ** -15, (d, lhs / rhs)                   # F
        cnt += 1
print("F. L'(E, 1) L(E_{-d}, 1) sqrt(d) = 4 w1 |w2| b(d)^2 hhat(P0) for the %d fundamental -d prime to 37" % cnt)
print("\nall assertions passed")
