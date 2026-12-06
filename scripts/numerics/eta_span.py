r"""S51 stage 14 (E5): eta quotients spanning spaces of modular forms at prime level, and the eta products of the
M24 cycle shapes. Standard library; exact in integers and fractions, except the L-values of part F (double precision,
margin stated). About 5 seconds.

Objects. An eta quotient of level N is f = prod_{delta | N} eta(delta z)^{r_delta}, eta(z) = q^{1/24} prod (1 - q^n).
Its weight is k = (sum r_delta)/2. By Newman and Gordon-Hughes ([source, S], S51-SOURCES 4) it lies in
M_k(Gamma_0(N), chi), chi(d) = ((-1)^k prod delta^{r_delta} / d), when sum delta r_delta = 0 and sum (N/delta) r_delta = 0
modulo 24. Its order at the cusp c/d (d | N) is Ligozat's
    ord_{c/d} f = N / (24 gcd(d, N/d) d) * sum_delta gcd(d, delta)^2 r_delta / delta.
At a prime p the only eta quotients are eta(z)^a eta(pz)^b, with ord_oo = (a + pb)/24 and ord_0 = (pa + b)/24; the
character is trivial iff p^b is a square, i.e. b is even (k even). u = eta(z)/eta(pz) and r_p = 24/gcd(12, p - 1)
(stage 6): u^{r_p} is a function on X_0(p) with divisor n_p((0) - (oo)), n_p = numerator((p - 1)/12) (the cuspidal
index, the order of the cuspidal group).

Asserted:
A. The dimensions of M_k, S_k(Gamma_0(p)) by the genus formula (integers), against S2(11) = 1, S2(23) = 2,
   S2(37) = 2, S2(389) = 32, S2(5077) = 422, S4(11) = 2.
B. Rouse-Webb's Lemma 12 at the ladder primes: an eta quotient of level p with trivial character (holomorphic or not)
   exists in weight k iff every k at 11 and 23, 12 | k at 37 and 5077, 4 | k at 389 (even k <= 48).
C. The chain: in each weight, the holomorphic eta quotients of level p are f_0 u^{j r_p}, j = 0, 1, ...; their
   orders at oo are spaced by exactly n_p; so there are at most floor((p + 1)k/(12 n_p)) + 1 of them, and they are
   linearly independent (distinct orders at oo).
D. Weight 2 on the ladder: 11 has exactly eta(z)^2 eta(11z)^2, which spans S2(Gamma_0(11)); 23 has exactly
   eta(z)^2 eta(23z)^2, which spans 1 of the 2 dimensions; 37, 389, 5077 have none. No prime p < 1000 has
   M2(Gamma_0(p)) spanned (every weight-2 eta quotient of prime level is cuspidal, and M2 has an Eisenstein line).
   n_p = 1 iff (p - 1) | 12 iff X_0(p) has genus 0 (p = 2, 3, 5, 7, 13). For even k <= 48 and primes p < 1000:
   M_k(Gamma_0(p)) is spanned by level-p eta quotients exactly at the genus-0 primes, in every weight where they
   exist; S_k(Gamma_0(p)) != 0 is spanned exactly there and at (p, k) = (11, 2).
E. The 21 cycle shapes of M24 ([source, S]: Mason; Dummit-Kisilevsky-McKay): sum delta a_delta = 24; with
   N = (least cycle) x (largest cycle) and k = (number of cycles)/2, each eta product is a cusp form on Gamma_0(N)
   with character chi (Ligozat order > 0 at every cusp), balanced (a_delta = a_{N/delta}), and multiplicative: its
   coefficients satisfy the Hecke relations of weight k and character chi to n <= 400.
F. The six of weight 2 ([1^2 11^2], [1 2 7 14], [1 3 5 15], [2^2 10^2], [2 4 6 12], [6^4]) are the newforms of the
   elliptic curves 11a1, 14a1, 15a1, 20a1, 24a1, 36a1: c(p) = p + 1 - #E(F_p) for good p < 400. Each has root number
   +1 (F(1/t) = t^2 F(t) at t = 1.3 to 1e-10, F(t) = f(it/sqrt N); by hand: balanced, so the Fricke sign is
   i^{-k} = -1) and L(f, 1) != 0 (to 1e-12, margin > 0.1): analytic rank 0.
   [1 23] is (theta_{[1,1,6]} - theta_{[2,1,3]})/2 to n <= 400 (the class group of Q(sqrt -23), order 3).
"""
from fractions import Fraction
from math import gcd, exp, pi, sqrt, isqrt


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = primes_upto(5100)


def kron(a, n):
    """the Kronecker symbol (a/n), n > 0."""
    if n == 1:
        return 1
    res = 1
    while n % 2 == 0:
        n //= 2
        if a % 2 == 0:
            return 0
        res *= 1 if a % 8 in (1, 7) else -1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def dims(p, k):
    """dim M_k, S_k(Gamma_0(p)) for p prime, k >= 2 even (the genus formula)."""
    e2, e3, einf = 1 + kron(-4, p), 1 + kron(-3, p), 2
    g = 1 + Fraction(p + 1, 12) - Fraction(e2, 4) - Fraction(e3, 3) - Fraction(einf, 2)
    assert g.denominator == 1
    g = int(g)
    if k == 2:
        return g + einf - 1, g
    m = (k - 1) * (g - 1) + (k // 4) * e2 + (k // 3) * e3 + (k // 2) * einf
    return m, m - einf


def eta_quotients(p, k, holo=True):
    """(a, b, ord_oo, ord_0) for eta(z)^a eta(pz)^b of weight k, level p, trivial character."""
    out = []
    lo, hi = (-2 * k - 26, 4 * k + 27) if holo else (-60 * k - 200, 60 * k + 201)
    for b in range(lo, hi):
        a = 2 * k - b
        if b % 2 or (a + p * b) % 24 or (p * a + b) % 24:
            continue
        oi, o0 = (a + p * b) // 24, (p * a + b) // 24
        if holo and (oi < 0 or o0 < 0):
            continue
        out.append((a, b, oi, o0))
    return sorted(out, key=lambda t: t[1])


def r_p(p):
    return 24 // gcd(12, p - 1)


def n_p(p):
    return Fraction(p - 1, 12).numerator


# A
LADDER = (11, 23, 37, 389, 5077)
assert [dims(p, 2)[1] for p in LADDER] == [1, 2, 2, 32, 422] and dims(11, 4) == (4, 2)            # A

# B: Lemma 12 (weakly holomorphic existence), by enumeration over a wide window of b
for p in LADDER:
    ks = [k for k in range(2, 49, 2) if eta_quotients(p, k, holo=False)]
    want = {11: range(2, 49, 2), 23: range(2, 49, 2), 37: range(12, 49, 12), 389: range(4, 49, 4),
            5077: range(12, 49, 12)}[p]
    assert ks == list(want), (p, ks)                                                             # B

# C: the chain, spaced by n_p
for p in [q for q in PR if 5 <= q < 1000] + [5077]:
    for k in range(2, 49, 2):
        eq = eta_quotients(p, k)
        for x, y in zip(eq, eq[1:]):
            assert y[1] - x[1] == r_p(p) and y[0] - x[0] == -r_p(p)                             # C
            assert y[2] - x[2] == n_p(p) and x[3] - y[3] == n_p(p)                              # C
        assert len(eq) <= (p + 1) * k // (12 * n_p(p)) + 1                                       # C
        assert len({t[2] for t in eq}) == len(eq)                                                # C: independent

# D: weight 2 on the ladder
w2 = {p: eta_quotients(p, 2) for p in LADDER}
assert w2[11] == [(2, 2, 1, 1)] and w2[23] == [(2, 2, 2, 2)]                                     # D
assert w2[37] == w2[389] == w2[5077] == []                                                        # D
SPANNED, MSPANNED = [], []
for p in [q for q in PR if q < 1000]:
    eq2 = eta_quotients(p, 2)
    assert all(o > 0 and z > 0 for _, _, o, z in eq2)                                             # D: cuspidal
    assert len(eq2) < dims(p, 2)[0]                                                               # D: M2 never
    assert (dims(p, 2)[1] == 0) == (n_p(p) == 1) == (12 % (p - 1) == 0)     # D: genus 0
    for k in range(2, 49, 2):
        eq = eta_quotients(p, k)
        cusp = [t for t in eq if t[2] > 0 and t[3] > 0]
        m, sk = dims(p, k)
        if sk and len(cusp) == sk:
            SPANNED.append((p, k))
        if len(eq) == m:
            MSPANNED.append((p, k))
GENUS0 = (2, 3, 5, 7, 13)
EXIST = {p: [k for k in range(2, 49, 2) if eta_quotients(p, k, holo=False)] for p in GENUS0}
print("S_k(Gamma_0(p)) != 0 spanned by level-p eta quotients (p < 1000, even k <= 48):", SPANNED)
print("M_k(Gamma_0(p)) spanned:", MSPANNED)
assert sorted(SPANNED) == sorted([(p, k) for p in GENUS0 for k in EXIST[p] if dims(p, k)[1]] + [(11, 2)])  # D
assert sorted(MSPANNED) == sorted((p, k) for p in GENUS0 for k in EXIST[p])                         # D
for p in LADDER:
    print("p = %d: n_p = %d, r_p = %d; weight 2: %d eta quotient(s), dim S2 = %d"
          % (p, n_p(p), r_p(p), len(w2[p]), dims(p, 2)[1]))


# E: M24
SHAPES = {
    "1A": {1: 24}, "2A": {1: 8, 2: 8}, "2B": {2: 12}, "3A": {1: 6, 3: 6}, "3B": {3: 8}, "4A": {2: 4, 4: 4},
    "4B": {1: 4, 2: 2, 4: 4}, "4C": {4: 6}, "5A": {1: 4, 5: 4}, "6A": {1: 2, 2: 2, 3: 2, 6: 2}, "6B": {6: 4},
    "7AB": {1: 3, 7: 3}, "8A": {1: 2, 2: 1, 4: 1, 8: 2}, "10A": {2: 2, 10: 2}, "11A": {1: 2, 11: 2},
    "12A": {2: 1, 4: 1, 6: 1, 12: 1}, "12B": {12: 2}, "14AB": {1: 1, 2: 1, 7: 1, 14: 1},
    "15AB": {1: 1, 3: 1, 5: 1, 15: 1}, "21AB": {3: 1, 21: 1}, "23AB": {1: 1, 23: 1},
}
B = 400


def eta_product(sh, B):
    """coefficients c(1..B) of q * prod_delta prod_n (1 - q^{delta n})^{a_delta} (sum delta a_delta = 24)."""
    c = [0] * (B + 1)
    c[0] = 1                                                   # the series prod (...), shifted by q below
    for d, a in sh.items():
        for _ in range(a):
            for n in range(1, B // d + 1):
                m = d * n
                for i in range(B, m - 1, -1):
                    c[i] -= c[i - m]
    return [0] + c[:B]                                         # c(n) = coefficient of q^{n-1} in the product


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


SIX = {}
for name, sh in SHAPES.items():
    assert sum(d * a for d, a in sh.items()) == 24                                                 # E
    k2 = sum(sh.values())
    assert k2 % 2 == 0
    k = k2 // 2
    N = min(sh) * max(sh)
    assert all(N % d == 0 for d in sh)
    assert all(sh.get(N // d, 0) == a for d, a in sh.items())                                     # E: balanced
    assert sum(N // d * a for d, a in sh.items()) % 24 == 0                                        # E
    s = 1
    for d, a in sh.items():
        s *= d ** a
    disc = (-1) ** k * s
    chi = lambda n, disc=disc: kron(disc, n)
    for d in divisors(N):
        o = Fraction(N, 24 * gcd(d, N // d) * d) * sum(Fraction(gcd(d, e) ** 2 * a, e) for e, a in sh.items())
        assert o > 0                                                                               # E: cusp form
    c = eta_product(sh, B)
    assert c[1] == 1
    for m in range(2, B + 1):                                  # multiplicativity
        for n in range(2, B // m + 1):
            if gcd(m, n) == 1:
                assert c[m * n] == c[m] * c[n], (name, m, n)                                       # E
    for p in PR:
        if p > B:
            break
        pj = p
        while pj * p <= B:
            if N % p == 0:
                assert c[pj * p] == c[p] * c[pj], (name, p)                                        # E
            else:
                prev = c[pj // p] if pj > p else 1
                assert c[pj * p] == c[p] * c[pj] - chi(p) * p ** (k - 1) * prev, (name, p)        # E
            pj *= p
    if k == 2:
        SIX[name] = (N, c)
assert sorted(N for N, _ in SIX.values()) == [11, 14, 15, 20, 24, 36]                              # E


# F: the six weight-2 shapes are elliptic curves of rank 0
CURVES = {11: (0, -1, 1, -10, -20), 14: (1, 0, 1, 4, -6), 15: (1, 1, 1, -10, -10), 20: (0, 1, 0, 4, 4),
          24: (0, -1, 0, -4, 4), 36: (0, 0, 0, 0, 1)}


def count_points(ai, p):
    a1, a2, a3, a4, a6 = ai
    n = 1
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0:
                n += 1
    return n


for name, (N, c) in SIX.items():
    for p in PR:
        if p >= B:
            break
        if N % p:
            assert c[p] == p + 1 - count_points(CURVES[N], p), (name, p)                         # F
    F = lambda t: sum(c[n] * exp(-2 * pi * n * t / sqrt(N)) for n in range(1, B + 1))
    t = 1.3                                    # Lambda(s) = eps Lambda(2 - s)  <=>  F(1/t) = eps t^2 F(t)
    assert abs(F(1 / t) - t * t * F(t)) < 1e-10 and abs(F(1 / t) + t * t * F(t)) > 1e-2            # F: eps = +1
    L1 = 2 * sum(c[n] / n * exp(-2 * pi * n / sqrt(N)) for n in range(1, B + 1))
    assert L1 > 0.1                                                                                 # F (tail < 1e-12)
    print("%-5s level %2d: L(f, 1) = %.10f" % (name, N, L1))
c23 = eta_product(SHAPES["23AB"], B)


def reps(form, n):
    a, b, cc = form
    r = 0
    R = isqrt(4 * n) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            if a * x * x + b * x * y + cc * y * y == n:
                r += 1
    return r


assert all(2 * c23[n] == reps((1, 1, 6), n) - reps((2, 1, 3), n) for n in range(1, B + 1))        # F
print("all assertions passed")
