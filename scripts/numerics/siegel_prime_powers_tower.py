#!/usr/bin/env python3
"""S65: climbing the prime powers and the genus tower for the Siegel Eisenstein series.

Run with python3 (numpy, sympy).  Every check asserts.

P1  genus two, good odd p (p does not divide N = 4nm - r^2):
      S_T(p) = chi p - 1, S_T(p^2) = -chi p, S_T(p^j) = 0 for j >= 3,  chi = (r^2 - 4nm / p),
    i.e. sum_j S_T(p^j) X^j = (1 - X)(1 + chi p X).
    The climbing identity behind it, for every T and every odd p, j >= 2:
      S_T(p^j) = Hens_j(T) + Z(p^{j-1}, p^{j-2}) - Z(p^{j-1}, p^{j-1}),
    Hens_j = the part with (b, c, x) not all divisible by p (zero at good p, by Hensel),
    Z(q, d) = sum over (b, c, x) mod q with d | bc - x^2 of e((mb + nc + rx)/q);
    Z(pq, d) = 0 when d | q (a free p-adic digit), Z(p, p) = 1 + S_T(p).
P2  Dirichlet algebra: for a coprime to 2N,  S_T = mu * g  with  g(d) = mu(d)^2 chi_D(d) d,
    and  sum_a S_T(a) a^{-s} = L(s - 1, chi_D) / (zeta(s) zeta(2s - 2))  away from 2N.
P3  the genus tower at a prime: the rank-one symmetric matrices mod p are lambda v v^t (the Veronese
    of P^{n-1}), so for EVERY n, T, p
      S^{(n)}_T(p) = p #Q_T(F_p) - #P^{n-1}(F_p),   Q_T = {T[v] = 0} the quadric of T,
    against Katsurada's good-prime polynomials (1 - X) prod_{i <= n/2} (1 - p^{2i} X^2) / (1 - chi p^{n/2} X);
    and genus three at p^2 (p = 3) by the elementary divisors over Z/9.
P4  higher class numbers: Garrett's sum rule (SiegelEisenstein/SiegelEisensteinCoeff.lean) + Maass's formula give
    Cohen's relation  sum_r H(k - 1, 4n - r^2) = 2 zeta(3 - 2k) sigma_{k-1}(n) / zeta(1 - k)  (k = 4..10),
    a tau(n) defect at k = 12, and Kronecker-Hurwitz at "k = 2" with its correction term.
P5  faithfulness: the coefficient sees the genus of T (content, discriminant), not its class.
    E8 represents x^2 + 5y^2 and 2x^2 + 2xy + 3y^2 (disc -20, two classes) equally often, = A_4(T)
    (Siegel-Weil, one class in the genus of E8); E8+E8 and D16+ (two classes, one genus) have equal
    genus-two theta coefficients, = A_8(T).  (They first differ in genus four, by Schottky's J: Igusa 1981.)
"""
import itertools
from fractions import Fraction as Fr
from math import gcd, isqrt, pi, cos, sin

import numpy as np
import sympy as sp
from sympy import bernoulli, divisors, factorint, mobius, divisor_sigma, primerange


def kron(D, n):
    return int(sp.functions.combinatorial.numbers.kronecker_symbol(D, n))


def zeta_neg_exact(m):
    v = sp.zeta(-m)
    return Fr(int(sp.numer(v)), int(sp.denom(v)))


def F2(b, c, x):
    return b * c - x * x


def e(t, q):
    return complex(cos(2 * pi * t / q), sin(2 * pi * t / q))


def rnd(z):
    v = round(z.real)
    assert abs(z - v) < 1e-6, z
    return v


# ---------- genus-two sums ----------
def S_T(T, a):
    n, r, m = T
    tot = 0j
    for b in range(a):
        for c in range(a):
            for x in range(a):
                q = F2(b, c, x)
                if q % a:
                    continue
                if gcd(gcd(gcd(gcd(b, c), x), q // a), a) != 1:
                    continue
                tot += e((m * b + n * c + r * x) % a, a)
    return rnd(tot)


def Z(T, q, d):
    n, r, m = T
    return rnd(sum(e((m * b + n * c + r * x) % q, q)
                   for b in range(q) for c in range(q) for x in range(q) if F2(b, c, x) % d == 0))


def hens(T, p, j):
    n, r, m = T
    a = p ** j
    return rnd(sum(e((m * b + n * c + r * x) % a, a)
                   for b in range(a) for c in range(a) for x in range(a)
                   if F2(b, c, x) % a == 0 and not (b % p == 0 and c % p == 0 and x % p == 0)))


TS = [(1, 0, 1), (1, 1, 1), (1, 1, 2), (2, 1, 3), (1, 0, 2), (3, 1, 2), (2, 2, 3), (1, 0, 5)]

# P1
for T in TS:
    n, r, m = T
    N = 4 * n * m - r * r
    for p in (3, 5, 7):
        js = range(1, 4) if p == 3 else range(1, 3)
        for j in js:
            if j >= 2:
                a = p ** j
                lhs = S_T(T, a)
                rhs = hens(T, p, j) + Z(T, p ** (j - 1), p ** (j - 2)) - Z(T, p ** (j - 1), p ** (j - 1))
                assert lhs == rhs, (T, p, j, lhs, rhs)
                assert Z(T, p ** (j - 1), p ** (j - 2)) == (1 if j == 1 else 0) or j - 1 == 0
            if N % p:
                chi = kron(r * r - 4 * n * m, p)
                want = {1: chi * p - 1, 2: -chi * p}.get(j, 0)
                assert S_T(T, p ** j) == want, (T, p, j)
                if j >= 2:
                    assert hens(T, p, j) == 0
    for p in (3, 5):
        assert Z(T, p, p) == 1 + S_T(T, p)
print("P1: S_T(p), S_T(p^2), S_T(p^3) = chi p - 1, -chi p, 0 at good odd p; climbing identity at all odd p  [ok]")

# P2
for T in TS:
    n, r, m = T
    N = 4 * n * m - r * r
    D = r * r - 4 * n * m
    for a in range(1, 46):
        if gcd(a, 2 * N) != 1:
            continue
        g = lambda d: mobius(d) ** 2 * kron(D, d) * d
        assert S_T(T, a) == sum(mobius(a // d) * g(d) for d in divisors(a)), (T, a)
print("P2: S_T = mu * (mu^2 chi_D id) on a coprime to 2N, a <= 45  [ok]")


# ---------- P3: the genus tower at a prime ----------
def sym_mats(n, q):
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    for vals in itertools.product(range(q), repeat=len(idx)):
        S = [[0] * n for _ in range(n)]
        for (i, j), v in zip(idx, vals):
            S[i][j] = S[j][i] = v
        yield S


def elem_div_exps(S, p, j):
    """exponents e_i <= j of the elementary divisors of S over Z/p^j."""
    q = p ** j
    A = [[x % q for x in row] for row in S]
    n = len(A)
    exps = []
    rows, cols = list(range(n)), list(range(n))
    while rows:
        best = None
        for i in rows:
            for k in cols:
                if A[i][k] % q:
                    v = 0
                    t = A[i][k]
                    while t % p == 0:
                        t //= p
                        v += 1
                    if best is None or v < best[0]:
                        best = (v, i, k)
        if best is None:
            exps += [j] * len(rows)
            break
        v, i, k = best
        exps.append(v)
        u = A[i][k] // p ** v
        uinv = pow(u, -1, q)
        for i2 in rows:
            if i2 != i and A[i2][k] % q:
                f = (A[i2][k] // p ** v) * uinv % q
                for k2 in cols:
                    A[i2][k2] = (A[i2][k2] - f * A[i][k2]) % q
        for k2 in cols:
            if k2 != k and A[i][k2] % q:
                f = (A[i][k2] // p ** v) * uinv % q
                for i2 in rows:
                    A[i2][k2] = (A[i2][k2] - f * A[i2][k]) % q
        rows.remove(i)
        cols.remove(k)
    return exps


def local_coeff(T2, p, j):
    """sum over symmetric S mod p^j with nu(S/p^j) = p^j of e(tr(T S)/p^j); T2 = 2T (even integral)."""
    n = len(T2)
    q = p ** j
    tot = 0j
    for S in sym_mats(n, q):
        ex = elem_div_exps(S, p, j)
        if sum(j - x for x in ex) != j:
            continue
        tr2 = sum(T2[i][k] * S[k][i] for i in range(n) for k in range(n))  # = 2 tr(TS)
        tot += e((tr2 // 2) % q, q)
    return rnd(tot)


def quadric_points(T2, p):
    n = len(T2)
    cnt = 0
    for v in itertools.product(range(p), repeat=n):
        if not any(v):
            continue
        # normalise: first nonzero coordinate = 1
        k = next(i for i in range(n) if v[i])
        if v[k] != 1:
            continue
        Tv = sum(T2[i][k2] * v[i] * v[k2] for i in range(n) for k2 in range(n)) // 2
        cnt += Tv % p == 0
    return cnt


def katsurada_good(n, chi, p, deg):
    X = sp.symbols('X')
    num = (1 - X) * sp.prod([1 - p ** (2 * i) * X ** 2 for i in range(1, n // 2 + 1)])
    f = num / (1 - chi * p ** (n // 2) * X) if n % 2 == 0 else num
    ser = sp.series(f, X, 0, deg + 1).removeO()
    return [int(ser.coeff(X, i)) for i in range(deg + 1)]


GRAMS = {
    2: [[[2, 1], [1, 2]], [[2, 0], [0, 4]], [[2, 1], [1, 4]]],
    3: [[[2, 0, 0], [0, 2, 0], [0, 0, 2]], [[2, 1, 0], [1, 2, 1], [0, 1, 2]], [[2, 1, 1], [1, 2, 1], [1, 1, 4]]],
    4: [[[2, 1, 0, 0], [1, 2, 1, 0], [0, 1, 2, 1], [0, 0, 1, 2]], [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]],
}
for n, Ts in GRAMS.items():
    for T2 in Ts:
        det2 = int(sp.Matrix(T2).det())
        for p in (3, 5) if n <= 3 else (3,):
            lc = local_coeff(T2, p, 1)
            proj = (p ** n - 1) // (p - 1)
            assert lc == p * quadric_points(T2, p) - proj, (n, T2, p)
            if det2 % p:
                chi = kron((-1) ** (n // 2) * det2, p) if n % 2 == 0 else 0
                assert lc == katsurada_good(n, chi, p, 1)[1], (n, T2, p, lc)
for T2 in GRAMS[3][:2]:
    lc2 = local_coeff(T2, 3, 2)
    assert lc2 == katsurada_good(3, 0, 3, 2)[2] == -9, lc2
print("P3: S^(n)_T(p) = p #Q_T(F_p) - #P^(n-1)(F_p) for n = 2, 3, 4 = Katsurada's good factor;"
      " genus three at 3^2 = -9  [ok]")


# ---------- P4: higher class numbers ----------
def fundamental(N):
    best = None
    for f in range(1, isqrt(N) + 1):
        if N % (f * f) == 0:
            D = -(N // (f * f))
            if (D % 4 == 1 or (D % 4 == 0 and (D // 4) % 4 in (2, 3))) and \
                    all(D % (q * q) for q in range(3, isqrt(-D) + 1, 2)):
                best = (D, f)
    return best


def L_neg(s, D):  # L(1 - s, chi_D)
    F = abs(D)
    B = sp.Rational(F) ** (s - 1) * sum(kron(D, a) * bernoulli(s, sp.Rational(a, F)) for a in range(1, F + 1))
    v = -B / s
    return Fr(int(sp.numer(v)), int(sp.denom(v)))


def cohenH(r, N):
    if N == 0:
        return zeta_neg_exact(2 * r - 1)
    if N % 4 in (1, 2):
        return Fr(0)
    D, f = fundamental(N)
    return L_neg(r, D) * sum(int(mobius(d)) * kron(D, d) * d ** (r - 1) * int(divisor_sigma(f // d, 2 * r - 1))
                             for d in divisors(f))


def hurwitz(N):  # H(N), class numbers weighted 1/2, 1/3; H(0) = -1/12
    if N == 0:
        return Fr(-1, 12)
    if N % 4 in (1, 2):
        return Fr(0)
    tot = Fr(0)
    for a in range(1, isqrt(N // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b * b + N) % (4 * a):
                continue
            c = (b * b + N) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            w = Fr(1, 2) if (a == b == c) or (b == 0 and a == c) else Fr(1)
            if a == b == c:
                w = Fr(1, 3)
            tot += w
    return tot


TAU = [0] * 31
prod = [1] + [0] * 30
for i in range(1, 31):
    for _ in range(24):
        prod = [prod[t] - (prod[t - i] if t >= i else 0) for t in range(31)]
for t in range(1, 31):
    TAU[t] = prod[t - 1]
assert TAU[1:4] == [1, -24, 252]

for k in (4, 6, 8, 10, 12):
    const = 2 * zeta_neg_exact(2 * k - 3) / zeta_neg_exact(k - 1)
    defects = []
    for nn in range(1, 16):
        lhs = sum(cohenH(k - 1, 4 * nn - r * r) for r in range(-isqrt(4 * nn), isqrt(4 * nn) + 1))
        defects.append(lhs - const * int(divisor_sigma(nn, k - 1)))
    if k < 12:
        assert all(d == 0 for d in defects), (k, defects)
    else:
        C = defects[0]
        assert C != 0 and all(defects[i] == C * TAU[i + 1] for i in range(15))
        C12 = C
for nn in range(1, 40):
    lhs = sum(hurwitz(4 * nn - r * r) for r in range(-isqrt(4 * nn), isqrt(4 * nn) + 1))
    assert lhs == 2 * int(divisor_sigma(nn, 1)) - sum(min(d, nn // d) for d in divisors(nn)), nn
print("P4: sum_r H(k-1, 4n - r^2) = 2 zeta(3-2k) sigma_{k-1}(n)/zeta(1-k) for k = 4..10;"
      f" at k = 12 the defect is {C12} tau(n); Kronecker-Hurwitz at k = 2  [ok]")


# ---------- P5: faithfulness ----------
def maassA(k, n, r, m):
    N = 4 * n * m - r * r
    if N < 0:
        return Fr(0)
    if n == r == m == 0:
        return Fr(1)
    g = gcd(gcd(n, r), m)
    pref = 2 / (zeta_neg_exact(k - 1) * zeta_neg_exact(2 * k - 3))
    return pref * sum(d ** (k - 1) * cohenH(k - 1, N // (d * d)) for d in divisors(g) if N % (d * d) == 0)


def e8_by_norm(maxn):
    """E8 in doubled coordinates, grouped by true norm v.v (even)."""
    out = {}
    R = isqrt(maxn)
    ints = np.array(list(itertools.product(range(-R, R + 1), repeat=8)), dtype=np.int64)
    ints = ints[(ints.sum(1) % 2 == 0) & ((ints ** 2).sum(1) <= maxn)] * 2
    odd = [o for o in range(-2 * R - 1, 2 * R + 2) if o % 2]
    halfs = np.array(list(itertools.product(odd, repeat=8)), dtype=np.int64)
    halfs = halfs[(halfs.sum(1) % 4 == 0) & ((halfs ** 2).sum(1) <= 4 * maxn)]
    allv = np.vstack([ints, halfs])
    nr = (allv ** 2).sum(1) // 4
    for t in range(0, maxn + 1, 2):
        out[t] = allv[nr == t]
    return out


E8 = e8_by_norm(10)
assert len(E8[2]) == 240 and len(E8[4]) == 2160 and len(E8[6]) == 6720


def rep_count(L, n, r, m, scale=4):
    G = L[2 * n] @ L[2 * m].T
    return int((G == r * scale).sum())


for T in [(1, 0, 5), (2, 2, 3), (1, 1, 3), (1, 0, 3), (2, 1, 2), (1, 1, 5)]:
    n, r, m = T
    assert rep_count(E8, n, r, m) == maassA(4, n, r, m), T
assert rep_count(E8, 1, 0, 5) == rep_count(E8, 2, 2, 3)


def d16plus_by_norm():
    out = {2: [], 4: []}
    for supp in itertools.combinations(range(16), 2):
        for s in itertools.product((1, -1), repeat=2):
            v = [0] * 16
            for i, si in zip(supp, s):
                v[i] = 2 * si
            out[2].append(v)
    for supp in itertools.combinations(range(16), 4):
        for s in itertools.product((1, -1), repeat=4):
            v = [0] * 16
            for i, si in zip(supp, s):
                v[i] = 2 * si
            out[4].append(v)
    for i in range(16):
        for si in (1, -1):
            v = [0] * 16
            v[i] = 4 * si
            out[4].append(v)
    for s in itertools.product((1, -1), repeat=15):
        last = 1 if s.count(-1) % 2 == 0 else -1
        out[4].append(list(s) + [last])
    return {t: np.array(v, dtype=np.int64) for t, v in out.items()}


D16 = d16plus_by_norm()
z8 = np.zeros((1, 8), dtype=np.int64)


def e8e8(t):
    parts = []
    for t1 in range(0, t + 1, 2):
        A = E8[t1] if t1 else z8
        B = E8[t - t1] if t - t1 else z8
        parts.append(np.hstack([np.repeat(A, len(B), 0), np.tile(B, (len(A), 1))]))
    return np.vstack(parts)


EE = {2: e8e8(2), 4: e8e8(4)}
assert len(EE[2]) == len(D16[2]) == 480 and len(EE[4]) == len(D16[4]) == 61920
for T in [(1, 0, 1), (1, 1, 1), (1, 2, 1), (1, 0, 2), (1, 1, 2), (1, 2, 2)]:
    n, r, m = T
    a = rep_count(EE, n, r, m)
    b = rep_count(D16, n, r, m)
    assert a == b == maassA(8, n, r, m), (T, a, b, maassA(8, n, r, m))
print("P5: E8 represents disc -20's two classes equally (", rep_count(E8, 1, 0, 5),
      "); E8+E8 and D16+ agree with A_8(T) in genus two  [ok]")
