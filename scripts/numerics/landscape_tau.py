"""S47 stage 1: the landscape of tau, sigma, Delta, phi, eta and 691.  Exact integer/rational arithmetic; asserts.

(a) Where tau comes from.
    - eta = q^(1/24) exp(-sum sigma_1(n) q^n / n): prod(1 - q^n) = exp(-sum sigma_1(n) q^n / n).
    - E4^2 = E8, i.e. sigma_7 = sigma_3 + 120 sum sigma_3 sigma_3 (S16(e)); E4^3 - E6^2 = 1728 Delta.
    - Ramanujan's convolution formula: tau = (65 sigma_11 + 691 sigma_5)/756 - (691/3) sum sigma_5 sigma_5.
    - Multiplicativity, the Hecke recursion, Deligne's bound (numerically).
(b) The congruences at the exceptional primes 2, 3, 5, 7, 23, 691, in the forms of docs/batches/S47-sources.md, and the
    partition congruences mod 5, 7, 11 (24 delta = 1 mod l).
(c) What they mean: the Eisenstein shape tau(p) = p^a + p^(11-a) mod l; the Dirichlet ring (phi = id * mu,
    sigma_k = id_k * 1, sigma = phi * d); B_12 and the six numerators of C2; the level-11 cousin (11a1: a_p = 1 + p
    mod 5, point counts).
(d) Where 691 appears: rank-24 theta series (Leech, E8^3) are integral exactly because tau = sigma_11 mod 691;
    the eta products eta(z)^a eta(Nz)^a, a = 24/(N + 1), are = Delta mod N (Frobenius), so tau(p) = a_p(11a) mod 11
    and Wilton's mod-23 rule is the weight-one form eta(z) eta(23z).
"""
from fractions import Fraction as F
from math import gcd, isqrt
import time

t0 = time.time()
N = 600  # q-expansions to q^N; congruences checked for 1 <= n <= N

# ---------------------------------------------------------------- arithmetic functions
divs = [[] for _ in range(N + 1)]
for d in range(1, N + 1):
    for m in range(d, N + 1, d):
        divs[m].append(d)


def sigma(k, n):
    return sum(d ** k for d in divs[n]) if n > 0 else 0


def sigma_mod(k, n, m):
    return sum(pow(d, k, m) for d in divs[n]) % m


SIG = {k: [sigma(k, n) for n in range(N + 1)] for k in (0, 1, 3, 5, 7, 9, 11)}
primes = [p for p in range(2, N + 1) if len(divs[p]) == 2]


# ---------------------------------------------------------------- truncated power series
def mul(a, b):
    c = [0] * (N + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(N + 1 - i):
                c[i + j] += ai * b[j]
    return c


def power(a, e):
    r = [1] + [0] * N
    while e:
        if e & 1:
            r = mul(r, a)
        e >>= 1
        if e:
            a = mul(a, a)
    return r


def subst(a, k):  # a(q^k)
    c = [0] * (N + 1)
    for i in range(0, N // k + 1):
        c[i * k] = a[i]
    return c


def shift(a, s=1):  # q^s a
    return [0] * s + a[: N + 1 - s]


# prod(1 - q^n) by Euler's pentagonal theorem
Eu = [0] * (N + 1)
k = 0
while True:
    done = True
    for j in ((k * (3 * k - 1)) // 2, (k * (3 * k + 1)) // 2):
        if j <= N:
            Eu[j] = (-1) ** k
            done = False
    if done:
        break
    k += 1
Eu[0] = 1

Delta = shift(power(Eu, 24))
tau = Delta
print(f"tau(1..6) = {tau[1:7]}")
assert tau[1:7] == [1, -24, 252, -1472, 4830, -6048]

# ================================================================ (a) where tau comes from
# (a1) eta: n g_n = -sum_{k=1}^n sigma_1(k) g_{n-k}, g = exp(-sum sigma_1(n) q^n / n)
g = [F(1)] + [F(0)] * N
for n in range(1, N + 1):
    g[n] = F(-sum(SIG[1][k] * g[n - k] for k in range(1, n + 1)), n)
assert all(x.denominator == 1 for x in g) and [int(x) for x in g] == Eu
print("(a1) prod(1 - q^n) = exp(-sum sigma_1(n) q^n / n) to q^%d: eta is the exponential of the sigma_1 series" % N)

# (a2) E4^2 = E8 and E4^3 - E6^2 = 1728 Delta
E4 = [1] + [240 * SIG[3][n] for n in range(1, N + 1)]
E6 = [1] + [-504 * SIG[5][n] for n in range(1, N + 1)]
E8 = [1] + [480 * SIG[7][n] for n in range(1, N + 1)]
assert mul(E4, E4) == E8
for n in range(1, N + 1):
    assert SIG[7][n] == SIG[3][n] + 120 * sum(SIG[3][m] * SIG[3][n - m] for m in range(1, n))
E4c = mul(mul(E4, E4), E4)
E6s = mul(E6, E6)
assert [x - y for x, y in zip(E4c, E6s)] == [1728 * t for t in tau]
print("(a2) E4^2 = E8 (sigma_7 = sigma_3 + 120 sum sigma_3 sigma_3) and E4^3 - E6^2 = 1728 Delta")

# (a3) Ramanujan's convolution formula (from E6^2 = E12 - (762048/691) Delta)
for n in range(1, N + 1):
    conv = sum(SIG[5][m] * SIG[5][n - m] for m in range(1, n))
    assert tau[n] == F(65 * SIG[11][n] + 691 * SIG[5][n], 756) - F(691, 3) * conv
print("(a3) tau(n) = (65 sigma_11 + 691 sigma_5)/756 - (691/3) sum sigma_5(m) sigma_5(n-m), n <= %d" % N)

# (a4) multiplicativity, Hecke recursion, Deligne's bound
for m in range(1, N + 1):
    for n in range(1, N // m + 1):
        if gcd(m, n) == 1:
            assert tau[m * n] == tau[m] * tau[n]
for p in primes:
    pk = [1, p]
    while pk[-1] * p <= N:
        pk.append(pk[-1] * p)
    for r in range(1, len(pk) - 1):
        assert tau[pk[r + 1]] == tau[p] * tau[pk[r]] - p ** 11 * tau[pk[r - 1]]
    assert tau[p] ** 2 <= 4 * p ** 11  # |tau(p)| <= 2 p^(11/2)
print("(a4) tau multiplicative, tau(p^(r+1)) = tau(p) tau(p^r) - p^11 tau(p^(r-1)), tau(p)^2 <= 4 p^11")

# ================================================================ (b) the congruences
checks = [  # (modulus, label, predicate on n, value mod modulus)
    (691, "sigma_11", lambda n: True, lambda n, m: SIG[11][n]),
    (7, "n sigma_3", lambda n: True, lambda n, m: n * SIG[3][n]),
    (49, "n sigma_9, n = 3,5,6 mod 7", lambda n: n % 7 in (3, 5, 6), lambda n, m: n * SIG[9][n]),
    (5, "n sigma_1", lambda n: True, lambda n, m: n * SIG[1][n]),
    (25, "n sigma_9 (all n)", lambda n: True, lambda n, m: n * SIG[9][n]),
    (125, "n^-30 sigma_71, 5 !| n", lambda n: n % 5, lambda n, m: pow(n, -30, m) * sigma_mod(71, n, m)),
    (27, "n^2 sigma_7 (all n)", lambda n: True, lambda n, m: n * n * SIG[7][n]),
    (81, "(n^2 + k) sigma_7, k = 0, 9", lambda n: n % 3, lambda n, m: (n * n + (0 if n % 3 == 1 else 9)) * SIG[7][n]),
    (3 ** 6, "n^-610 sigma_1231, n = 1 mod 3", lambda n: n % 3 == 1,
     lambda n, m: pow(n, -610, m) * sigma_mod(1231, n, m)),
    (3 ** 7, "n^-610 sigma_1231, n = 2 mod 3", lambda n: n % 3 == 2,
     lambda n, m: pow(n, -610, m) * sigma_mod(1231, n, m)),
    (2 ** 8, "sigma_11, n odd", lambda n: n % 2, lambda n, m: SIG[11][n]),
    (2 ** 11, "sigma_11, n = 1 mod 8", lambda n: n % 8 == 1, lambda n, m: SIG[11][n]),
    (2 ** 12, "1537 sigma_11, n = 5 mod 8", lambda n: n % 8 == 5, lambda n, m: 1537 * SIG[11][n]),
    (2 ** 13, "1217 sigma_11, n = 3 mod 8", lambda n: n % 8 == 3, lambda n, m: 1217 * SIG[11][n]),
    (2 ** 14, "705 sigma_11, n = 7 mod 8", lambda n: n % 8 == 7, lambda n, m: 705 * SIG[11][n]),
]
print("(b) congruences, 1 <= n <= %d:" % N)
for m, label, cond, val in checks:
    cnt = 0
    for n in range(1, N + 1):
        if cond(n):
            assert (tau[n] - val(n, m)) % m == 0, (m, label, n)
            cnt += 1
    print(f"    tau = {label:34s} mod {m:6d}   ({cnt} values)")
# the coprimality conditions of the source are not needed for 25 and 27 (S47-SOURCES item 7); 5 | n and 3 | n occur:
assert any(n % 5 == 0 for n in range(1, N + 1)) and any(n % 3 == 0 for n in range(1, N + 1))


# Wilton mod 23 through x^3 - x - 1, and the weight-one form eta(z) eta(23z)
def roots_cubic(p):
    return sum(1 for x in range(p) if (x ** 3 - x - 1) % p == 0)


def legendre(a, p):  # p odd prime
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def kron_neg(Nn, p):  # Kronecker symbol (-N / p), N = 7 or 23 (-N = 1 mod 8)
    if p == 2:
        return 1
    return legendre(-Nn, p)


f23 = shift(mul(Eu, subst(Eu, 23)))
wil = {1: 0, 3: 2, 0: -1}
for p in primes:
    if p == 23:
        continue
    r = roots_cubic(p)
    assert r in (0, 1, 3)
    trace = wil[r]
    assert f23[p] == trace  # exact: the S3 representation's character
    assert (tau[p] - trace) % 23 == 0
    assert (r == 1) == (kron_neg(23, p) == -1)
    rep = any((p - 23 * v * v) >= 0 and isqrt(p - 23 * v * v) ** 2 == p - 23 * v * v for v in range(isqrt(p // 23) + 1))
    assert (r == 3) == rep
    if r == 3:
        assert (tau[p] - SIG[11][p]) % 23 ** 2 == 0
print("    Wilton mod 23 (p < %d): tau(p) = 0, 2, -1 as x^3 - x - 1 has 1, 3, 0 roots mod p; = a_p(eta(z)eta(23z))"
      " exactly; mod 23^2 = sigma_11 for p = u^2 + 23 v^2" % N)

# partition congruences
P = [1] + [0] * N
for n in range(1, N + 1):
    s, k = 0, 1
    while True:
        g1, g2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        if g1 > n:
            break
        sgn = 1 if k % 2 else -1
        s += sgn * P[n - g1]
        if g2 <= n:
            s += sgn * P[n - g2]
        k += 1
    P[n] = s
assert mul(P, Eu) == [1] + [0] * N
for l, delta in ((5, 4), (7, 5), (11, 6)):
    assert (24 * delta) % l == 1
    assert all(P[n] % l == 0 for n in range(delta, N + 1, l))
print("    partitions: p(5n+4) = 0 (5), p(7n+5) = 0 (7), p(11n+6) = 0 (11); 24 delta = 1 mod l")

# ================================================================ (c) what they mean
# Eisenstein shape: tau(p) = p^a + p^(11-a) mod l for p != l: rho mod l = chi^a + chi^(11-a)
for l, a in ((2, 0), (3, 2), (5, 1), (7, 1), (691, 0)):
    for p in primes:
        if p != l:
            assert (tau[p] - p ** a - p ** (11 - a)) % l == 0
print("(c) Eisenstein shape at primes p != l: tau(p) = p^a + p^(11-a) mod l for (l, a) = (2,0), (3,2), (5,1), (7,1),"
      " (691,0)")


# Dirichlet ring
def conv(f, h):
    return [0] + [sum(f[d] * h[n // d] for d in divs[n]) for n in range(1, N + 1)]


mu = [0] * (N + 1)
mu[1] = 1
for n in range(1, N + 1):
    for m in range(2 * n, N + 1, n):
        mu[m] -= mu[n]
phi = [0] + [sum(1 for k in range(1, n + 1) if gcd(k, n) == 1) for n in range(1, N + 1)]
one = [0] + [1] * N
idf = list(range(N + 1))
assert conv(idf, mu) == phi
for kk in (0, 1, 3, 11):
    assert conv([n ** kk if n else 0 for n in range(N + 1)], one) == SIG[kk]
assert conv(phi, SIG[0]) == SIG[1]
assert sum(1 for k in range(1, 692) if gcd(k, 691) == 1) == 690 and all(691 % d for d in range(2, 27))
print("    Dirichlet ring: phi = id * mu, sigma_k = id_k * 1, sigma = phi * d (n <= %d); phi(691) = 690" % N)

# Bernoulli numbers and the six numerators of C2 (MorleySmithFormal/RamanujanCongruences)
B = [F(1)]
for m in range(1, 27):
    s = F(0)
    for j in range(m):
        c = 1  # binomial(m + 1, j)
        for t in range(j):
            c = c * (m + 1 - t) // (t + 1)
        s += c * B[j]
    B.append(-s / (m + 1))
assert B[12] == F(-691, 2730)
assert F(24) / B[12] == F(-65520, 691) and gcd(65520, 691) == 1 and 65520 == 2 ** 4 * 3 ** 2 * 5 * 7 * 13
nums = {k: (B[k] / (2 * k)).numerator for k in (12, 16, 18, 20, 22, 26)}
assert [abs(v) for v in nums.values()] == [691, 3617, 43867, 174611, 77683, 657931]
print("    B_12 = -691/2730, 2k/B_k = -65520/691 at k = 12; numerators of B_k/2k for k = 12..26 are C2's six moduli")

# the level-11 cousin: f11 = eta(z)^2 eta(11z)^2 is 11a1
f11 = shift(mul(power(Eu, 2), power(subst(Eu, 11), 2)))


def count_11a1(p):  # y^2 + y = x^3 - x^2 - 10x - 20, projective
    cnt = 1
    sq = {}
    for y in range(p):
        v = (y * y + y) % p
        sq[v] = sq.get(v, 0) + 1
    for x in range(p):
        cnt += sq.get((x ** 3 - x * x - 10 * x - 20) % p, 0)
    return cnt


for p in primes:
    if p == 11:
        continue
    assert (f11[p] - 1 - p) % 5 == 0
    if p < 200:
        assert f11[p] == p + 1 - count_11a1(p)
assert f11[11] == 1
print("    11a1: a_p = p + 1 - #E(F_p) (p < 200, p != 11), a_p = 1 + p mod 5 (p < %d, p != 11): rho_5 = 1 + chi_5" % N)

# ================================================================ (d) where 691 appears
E12 = [F(1)] + [F(65520, 691) * SIG[11][n] for n in range(1, N + 1)]


def theta24(r1):
    """E12 + (r1 - 65520/691) Delta: the theta series of an even unimodular rank-24 lattice with r1 roots."""
    c = r1 - F(65520, 691)
    return [e + c * t for e, t in zip(E12, tau)]


leech = theta24(0)
assert all(x.denominator == 1 for x in leech)
leech = [int(x) for x in leech]
assert leech[:5] == [1, 0, 196560, 16773120, 398034000]
assert leech == [x - 720 * t for x, t in zip(E4c, tau)]  # = E4^3 - 720 Delta
assert all(x % 65520 == 0 for x in leech[1:])
assert all(tau[m] <= SIG[11][m] for m in range(1, N + 1)) and all(tau[m] < SIG[11][m] for m in range(2, N + 1))
e8cube = theta24(720)
assert [int(x) for x in e8cube] == E4c
for r1 in range(0, 2000, 24):
    th = theta24(r1)
    assert all(x.denominator == 1 for x in th)
    assert th[2] + 24 * th[1] == 196560
assert SIG[11][2] - tau[2] == 2073 == 3 * 691 and 196560 == 65520 * 3
print("(d) Theta_Leech = E12 - (65520/691) Delta = E4^3 - 720 Delta: integral, r = 1, 0, 196560, 16773120, 398034000;")
print("    65520 | r(m) for m >= 1; tau(m) < sigma_11(m) for 2 <= m <= %d; E4^3 = E12 + (720 - 65520/691) Delta;" % N)
print("    every E12 + (r1 - 65520/691) Delta (r1 = 0, 24, ..., 1992) is integral with r(2) + 24 r(1) = 196560")

# eta products eta(z)^a eta(Nz)^a, a = 24/(N + 1)
levels = [n for n in range(1, 25) if 24 % (n + 1) == 0]
assert levels == [1, 2, 3, 5, 7, 11, 23]
assert all(len(divs[n]) == 2 for n in levels[1:])  # every level > 1 is prime
print("    levels with (N + 1) | 24: %s; all prime except 1; cycle shapes 1^a N^a have a + Na = 24" % levels)
for Nl in levels:
    a = 24 // (Nl + 1)
    assert a + Nl * a == 24
    fN = shift(mul(power(Eu, a), power(subst(Eu, Nl), a)))
    if Nl > 1:
        assert all((fN[n] - tau[n]) % Nl == 0 for n in range(N + 1))  # Frobenius: (1 - x)^N = 1 - x^N mod N
    # Hecke eigenform checks: multiplicativity and a(p^2) = a(p)^2 - chi(p) p^(a-1), p !| N
    for m in range(1, 60):
        for n in range(1, 60):
            if gcd(m, n) == 1 and m * n <= N:
                assert fN[m * n] == fN[m] * fN[n]
    for p in primes:
        if p * p > N or Nl % p == 0:
            continue
        chi = kron_neg(Nl, p) if Nl in (7, 23) else 1
        assert fN[p * p] == fN[p] ** 2 - chi * p ** (a - 1)
    print(f"    N = {Nl:2d}: eta(z)^{a} eta({Nl}z)^{a}, weight {a:2d}, eigenform checks pass"
          + (f"; = Delta mod {Nl} for all n <= {N}" if Nl > 1 else " (= Delta)"))
assert all((f11[p] - tau[p]) % 11 == 0 for p in primes)
print("    so tau(p) = a_p(11a) mod 11 and a_p(11a) = 1 + p mod 5: level 1 -> (mod 11) level 11 -> (mod 5) Eisenstein")
print("    worked example p = 2: tau(2) = -24 = -2 = a_2(11a) mod 11, a_2 = -2 = 3 = 1 + 2 mod 5;"
      " sigma_11(2) - tau(2) = 2073 = 3*691, r_Leech(4) = 3*65520")
print(f"all assertions pass ({time.time() - t0:.1f} s)")
