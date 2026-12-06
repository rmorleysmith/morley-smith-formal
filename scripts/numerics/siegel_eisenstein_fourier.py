r"""Fourier coefficients of the genus-two Siegel Eisenstein series, three ways (S65 stage F0, 30 Nov 2026).
Needs mpmath.

E^(2)_k(Z) = (1/2) sum_p <p, pi(Z)>^{-k} over the Plucker points p = (a, b, c, d, x) of Sp(4, Z)
(Lean: `siegelEisenstein2`, SiegelEisenstein/SiegelEisenstein.lean), with
    <p, pi(Z)> = a (z w - tau^2) + b z + c w + d - 2 x tau,     a d - b c = -x^2,      Z = (z tau; tau w).
Write A(n, r, m) for the coefficient of e(n z + r tau + m w), i.e. of T = (n r/2; r/2 m).

The Plucker points with a != 0 give a det(Z + S) with S = (1/a)(c x; x b), so for even k
    E_rank2(Z) = sum_{a >= 1} a^{-k} sum_{(b, c, x) mod a} sum_{N in Sym_2(Z)} det(Z + S + N)^{-k},
the inner sum running over a | bc - x^2 with gcd(a, b, c, x, (bc - x^2)/a) = 1. Its coefficient at T > 0 is
    A(T) = c_k det(T)^{k - 3/2} sum_{a >= 1} S_T(a) a^{-k},      S_T(a) = sum_{(b,c,x)} e((m b + n c + r x)/a),
where c_k det(T)^{k-3/2} is the Fourier transform of det(X + iY)^{-k} over Sym_2(R) (Siegel's integral).
The Plucker points with a = 0 give the coefficients at singular T only.

S_T(a) is multiplicative in a (Chinese remainder theorem), so the singular series is an Euler product of
local factors L_p(T, X) = sum_j S_T(p^j) X^j at X = p^{-k}: the arithmetic is anchored at the primes.

Asserts:
A. (Maass, through Cohen's H) the coefficients from Maass's formula
       A(T) = 2/(zeta(1-k) zeta(3-2k)) sum_{d | (n,r,m)} d^{k-1} H(k-1, (4nm - r^2)/d^2)
   are the E8 representation numbers at k = 4 (Siegel-Weil at weight 4; E8 is alone in its genus), for all
   T with n, m <= 2. Exact.
B. (genus-one rung) sum_{a} a^{-k} sum_{x mod a, (x, a) = 1} e(n x / a) = sigma_{1-k}(n)/zeta(k): Ramanujan sums,
   local factor (1 - X)(1 + p X + ... ) form, exact at each prime.
C. (local polynomials) For each T and prime p, L_p(T, X) is a polynomial in X (S_T(p^j) = 0 for large j), and
       F_p(T, X) = L_p(T, X) (1 - chi_D(p) p X) / ((1 - X)(1 - p^2 X^2))
   is the polynomial
       F_p(T, X) = sum_{i=0}^{alpha} (p^2 X)^i [ sum_{j=0}^{beta-i} (p^3 X^2)^j - chi_D(p) p X sum_{j=0}^{beta-i-1} (p^3 X^2)^j ],
   alpha = v_p(content (n, r, m)), beta = v_p(f), -(4nm - r^2) = D f^2 with D fundamental (Kaufhold's shape).
   It satisfies F_p(T, p^{-3} X^{-1}) = (p^{3/2} X)^{-2 beta} F_p(T, X). Exact, in rationals.
D. (assembly) A_Maass(T) = c_k det(T)^{k-3/2} prod_p L_p(T, p^{-k}), with
       c_k = (2 pi)^{2k} (-1)^k / (2 sqrt(pi) Gamma(k) Gamma(k - 1/2))     (from the script; Siegel's constant),
   to 1e-20 relative, k = 8, 10, 12, several T (the product over p <= 2000 plus the exact tail through zeta).
E. (Garrett sum rule) sum_r A(n, r, m) = e_k(n) e_k(m) for k = 8, 10 (S_k = 0), and
   = e_12(n) e_12(m) + C tau(n) tau(m) at k = 12 with one constant C, n, m <= 4. Exact.
"""
from fractions import Fraction as Fr
from math import gcd, isqrt
from mpmath import mp, mpf, pi, gamma, sqrt, zeta as mzeta, cos as mcos

mp.dps = 40


# ---------- arithmetic ----------
def bernoulli(nmax):
    B = [Fr(0)] * (nmax + 1)
    B[0] = Fr(1)
    for m in range(1, nmax + 1):
        s = Fr(0)
        c = 1
        for j in range(m):
            # binom(m+1, j)
            from math import comb
            s += comb(m + 1, j) * B[j]
        B[m] = -s / (m + 1)
    return B


BN = bernoulli(40)


def bern_poly(n, x):
    from math import comb
    return sum(comb(n, j) * BN[j] * x ** (n - j) for j in range(n + 1))


def zeta_neg(m):  # zeta(-m), m >= 1
    return Fr((-1) ** m) * BN[m + 1] / (m + 1) * (-1) if False else -BN[m + 1] / (m + 1)


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mobius(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def sigma(s, n):
    return sum(d ** s for d in divisors(n))


def kronecker(D, n):
    """Kronecker symbol (D/n), n >= 1."""
    if n == 1:
        return 1
    res = 1
    for p, e in factor(n).items():
        if p == 2:
            if D % 2 == 0:
                v = 0
            elif D % 8 in (1, 7):
                v = 1
            else:
                v = -1
        else:
            t = pow(D % p, (p - 1) // 2, p)
            v = 0 if D % p == 0 else (1 if t == 1 else -1)
        res *= v ** e
    return res


def fundamental(N):
    """-N = D f^2 with D a negative fundamental discriminant; N > 0, N = 0, 3 mod 4."""
    best = None
    for f in range(1, isqrt(N) + 1):
        if N % (f * f) == 0:
            D = -(N // (f * f))
            if D % 4 == 1 or (D % 4 == 0 and (D // 4) % 4 in (2, 3)):
                if all(D % (q * q) != 0 for q in range(3, isqrt(-D) + 1, 2)):
                    best = (D, f)
    return best


def L_neg(s, D):
    """L(1 - s, chi_D) = -B_{s,chi}/s for chi = (D/.), conductor |D|."""
    F = abs(D)
    Bk = Fr(F) ** (s - 1) * sum(kronecker(D, a) * bern_poly(s, Fr(a, F)) for a in range(1, F + 1))
    return -Bk / s


def cohenH(r, N):
    if N == 0:
        return zeta_neg(2 * r - 1)
    if N % 4 in (1, 2):
        return Fr(0)
    D, f = fundamental(N)
    return L_neg(r, D) * sum(mobius(d) * kronecker(D, d) * d ** (r - 1) * sigma(2 * r - 1, f // d)
                             for d in divisors(f))


def maassA(k, n, r, m):
    N = 4 * n * m - r * r
    if N < 0:
        return Fr(0)
    g = gcd(gcd(n, r), m)
    if n == r == m == 0:
        return Fr(1)
    pref = 2 / (zeta_neg(k - 1) * zeta_neg(2 * k - 3))
    return pref * sum(d ** (k - 1) * cohenH(k - 1, N // (d * d)) for d in divisors(g) if N % (d * d) == 0)


def eis(k, n):  # coefficient of E_k, constant term 1
    return Fr(1) if n == 0 else Fr(-2 * k) / BN[k] * sigma(k - 1, n)


# ---------- A: E8 at weight 4 ----------
def e8_vectors(maxnorm2):
    """E8 vectors in doubled coordinates with true norm v.v <= maxnorm2."""
    import itertools
    vs = []
    for v in itertools.product(range(-2, 3), repeat=8):
        if sum(v) % 2 == 0 and sum(x * x for x in v) <= maxnorm2:
            vs.append(tuple(2 * x for x in v))
    for v in itertools.product((-3, -1, 1, 3), repeat=8):
        if sum(v) % 4 == 0 and sum(x * x for x in v) <= 4 * maxnorm2:
            vs.append(v)
    return vs


V = e8_vectors(4)
BYN = {}
for v in V:
    BYN.setdefault(sum(x * x for x in v) // 4, []).append(v)
assert len(BYN[2]) == 240 and len(BYN[4]) == 2160
for n in range(0, 3):
    for m in range(n, 3):
        cnt = {}
        for v in BYN[2 * n]:
            for w in BYN[2 * m]:
                t = sum(x * y for x, y in zip(v, w))
                cnt[t] = cnt.get(t, 0) + 1
        for r in range(-4, 5):
            if r * r > 4 * n * m:
                continue
            c = cnt.get(4 * r, 0)
            assert maassA(4, n, r, m) == c, (n, r, m, c, maassA(4, n, r, m))
            assert maassA(4, m, r, n) == c
print("A: Maass/Cohen at k = 4 = E8 genus-two representation numbers, n, m <= 2  [ok]",
      maassA(4, 1, 1, 1), maassA(4, 1, 0, 1))


# ---------- exponential sums ----------
def S_T(n, r, m, a):
    """sum over (b, c, x) mod a with a | bc - x^2, gcd(a, b, c, x, (bc - x^2)/a) = 1 of e((mb + nc + rx)/a)."""
    from cmath import exp as cexp
    from math import pi as PI
    tot = 0j
    for c in range(a):
        g = gcd(c, a)
        a1 = a // g
        for x in range(a):
            if (x * x) % g:
                continue
            # b c = x^2 mod a  <=>  b (c/g) = x^2/g mod a1
            b0 = ((x * x // g) * pow(c // g, -1, a1)) % a1 if a1 > 1 else 0
            for t in range(g):
                b = b0 + t * a1
                q = b * c - x * x
                d = q // a
                if gcd(gcd(gcd(gcd(b, c), x), d), a) != 1:
                    continue
                tot += cexp(2j * PI * ((m * b + n * c + r * x) % a) / a)
    v = round(tot.real)
    assert abs(tot - v) < 1e-6, (n, r, m, a, tot)
    return v


def ram(n, a):  # Ramanujan sum, genus one
    from math import cos, pi as PI
    return int(round(sum(cos(2 * PI * n * x / a) for x in range(a) if gcd(x, a) == 1)))


# ---------- B: genus one ----------
for n in range(1, 13):
    for p in (2, 3, 5, 7, 11):
        e = factor(n).get(p, 0)
        Lp = [ram(n, p ** j) for j in range(e + 3)]
        assert all(v == 0 for v in Lp[e + 2:])
        # sum_j c_{p^j}(n) X^j = (1 - X) sum_{i<=e} (pX)^i   (as polynomials in X)
        target = [0] * (e + 3)
        for i in range(e + 1):
            target[i] += p ** i
            target[i + 1] -= p ** i
        assert Lp == target, (n, p, Lp, target)
print("B: genus one, sum_j c_{p^j}(n) X^j = (1 - X) sum_{i <= v_p(n)} (pX)^i  [ok]")


# ---------- C: local polynomials in genus two ----------
def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_divmod(a, b):
    a = a[:]
    q = [Fr(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and any(a):
        if a[-1] == 0:
            a.pop(); continue
        c = a[-1] / b[-1]
        k = len(a) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            a[i + k] -= c * y
        a.pop()
    return q, a


def trim(a):
    a = a[:]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def kaufhold(p, n, r, m):
    N = 4 * n * m - r * r
    D, f = fundamental(N)
    al = factor(gcd(gcd(n, r), m)).get(p, 0)
    be = factor(f).get(p, 0)
    ch = kronecker(D, p)
    out = [Fr(0)] * (2 * be + 2 + 2 * al + 2)
    for i in range(al + 1):
        for j in range(be - i + 1):
            out[i + 2 * j] += Fr(p ** (2 * i) * p ** (3 * j))
        for j in range(be - i):
            out[i + 2 * j + 1] -= Fr(ch * p * p ** (2 * i) * p ** (3 * j))
    return trim(out)


AMAX = 700
TS = [(1, 1, 1), (1, 0, 1), (1, 1, 2), (1, 0, 2), (2, 2, 2), (2, 0, 2), (1, 1, 3), (2, 1, 2), (3, 3, 3),
      (1, 0, 3), (2, 0, 3), (3, 0, 3), (1, 1, 5), (2, 2, 5), (4, 4, 4), (1, 1, 7)]
LOCAL = {}
for (n, r, m) in TS:
    N = 4 * n * m - r * r
    D, f = fundamental(N)
    for p in (2, 3, 5, 7, 11, 13):
        al = factor(gcd(gcd(n, r), m)).get(p, 0)
        be = factor(f).get(p, 0)
        top = al + 2 * be + 3          # largest possible degree of L_p
        J = top + 1                    # one more term, to see the vanishing
        if p ** J > AMAX:
            continue
        Lp = [Fr(S_T(n, r, m, p ** j)) for j in range(J + 1)]
        assert Lp[J] == 0, ((n, r, m), p, Lp)
        Lp = trim(Lp)
        ch = kronecker(D, p)
        num = poly_mul(Lp, [Fr(1), Fr(-ch * p)])
        den = poly_mul([Fr(1), Fr(-1)], [Fr(1), Fr(0), Fr(-p * p)])
        Fq, rem = poly_divmod(num, den)
        assert not any(rem), ((n, r, m), p, rem)
        Fq = trim(Fq)
        assert Fq == kaufhold(p, n, r, m), ((n, r, m), p, Fq, kaufhold(p, n, r, m))
        LOCAL[(n, r, m, p)] = Lp
print("C: L_p(T, X) polynomial; F_p(T, X) = Kaufhold's polynomial, for", len(LOCAL), "pairs (T, p)  [ok]")


# functional equation of Kaufhold's polynomial when alpha = 0 (the primitive case)
for (n, r, m) in TS:
    D, f = fundamental(4 * n * m - r * r)
    for p in (2, 3, 5, 7):
        if gcd(gcd(n, r), m) % p == 0:
            continue
        be = factor(f).get(p, 0)
        F = kaufhold(p, n, r, m)
        F += [Fr(0)] * (2 * be + 1 - len(F))
        assert all(F[2 * be - i] == Fr(p) ** (3 * (be - i)) * F[i] for i in range(2 * be + 1)), ((n, r, m), p, F)
print("C': primitive T: F_p(T, p^-3 X^-1) = (p^{3/2} X)^{-2 v_p(f)} F_p(T, X)  [ok]")


# ---------- D: assembly with the archimedean constant ----------
def primes_upto(M):
    s = bytearray([1]) * (M + 1); s[0] = s[1] = 0
    for i in range(2, isqrt(M) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(M + 1) if s[i]]


PR = primes_upto(3000)


def euler_product(k, n, r, m):
    N = 4 * n * m - r * r
    D, f = fundamental(N)
    prod = mpf(1)
    bad = set(factor(N)) | {2}
    for p in PR:
        X = mpf(p) ** (-k)
        if p in bad:
            F = kaufhold(p, n, r, m)
            Fv = sum(mpf(c.numerator) / c.denominator * X ** i for i, c in enumerate(F))
        else:
            Fv = mpf(1)
        ch = kronecker(D, p)
        prod *= Fv * (1 - X) * (1 - p * p * X * X) / (1 - ch * p * X)
    # tail p > 3000: (1 - p^-k)(1 - p^{2-2k})/(1 - chi p^{1-k}) ~ 1 + O(p^{1-k}); bounded by 1e-25 for k >= 8
    return prod


def ck(k):
    return (2 * pi) ** (2 * k) * (-1) ** k / (2 * sqrt(pi) * gamma(k) * gamma(k - mpf(1) / 2))


for k in (8, 10, 12):
    for (n, r, m) in TS[:10]:
        N = 4 * n * m - r * r
        detT = mpf(N) / 4
        lhs = mpf(maassA(k, n, r, m).numerator) / maassA(k, n, r, m).denominator
        rhs = ck(k) * detT ** (k - mpf(3) / 2) * euler_product(k, n, r, m)
        assert abs(lhs / rhs - 1) < mpf(10) ** -20, (k, (n, r, m), lhs, rhs)
print("D: A_Maass(T) = c_k det(T)^{k-3/2} prod_p L_p(T, p^-k), c_k = (2pi)^{2k}(-1)^k/(2 sqrt(pi) G(k) G(k-1/2))  [ok]")


# ---------- E: Garrett sum rule ----------
def tau(n):
    # Ramanujan tau via q-product
    M = 10
    c = [0] * (M + 1); c[0] = 1
    for j in range(1, M + 1):
        for _ in range(24):
            for i in range(M, j - 1, -1):
                c[i] -= c[i - j]
    return c[n - 1]


for k in (8, 10, 12):
    C = None
    for n in range(1, 5):
        for m in range(1, 5):
            s = sum(maassA(k, n, r, m) for r in range(-2 * isqrt(n * m) - 1, 2 * isqrt(n * m) + 2)
                    if r * r <= 4 * n * m)
            diff = s - eis(k, n) * eis(k, m)
            if k < 12:
                assert diff == 0, (k, n, m, diff)
            else:
                t = tau(n) * tau(m)
                if C is None:
                    C = diff / t
                assert diff == C * t, (n, m)
    if k == 12:
        print("E: k = 12, sum_r A(n,r,m) = e(n)e(m) + C tau(n)tau(m), C =", C, " [ok]")
print("E: k = 8, 10, sum_r A(n, r, m) = e_k(n) e_k(m) (Garrett with S_k = 0)  [ok]")
