"""Numerical tests of the precise counterparts of the author's physics programme of 20 Nov 2026.
Modelling only: each section tests a mathematical statement, not a physical one.

(A) "A Dirac delta from infinite sums of orthogonal moments": completeness of the Fourier basis on
    the circle. The heat kernel sum_n e^{-4 pi^2 n^2 t} e^{2 pi i n x} (Jacobi theta) tends to the
    Dirac comb as t -> 0.
(B) "Balance at 1/2" for the Gaussian field Q(i) and the Eisenstein field Q(sqrt -3): half the primes
    split in each (p = 1 mod 4, p = 1 mod 3); a quarter split in the compositum Q(zeta_12). Also
    Chebyshev's bias, whose sign pattern is governed by the zeros of L(s, chi) on the critical line
    (Rubinstein-Sarnak, assuming GRH; from memory).
(C) The square and hexagonal lattices: r_{Z^2}(n) = 4 (1 * chi_-4)(n), r_{A2}(n) = 6 (1 * chi_-3)(n), so
    their theta series have L-functions 4 zeta(s) L(s, chi_-4) and 6 zeta(s) L(s, chi_-3)
    (Dedekind zeta functions of Q(i), Q(sqrt -3)).
(D) CM forms versus Ramanujan's Delta: eta(4z)^2 eta(8z)^2 (curve 32a, CM by Z[i]) and
    eta(3z)^2 eta(9z)^2 (27a, CM by Z[rho]) have a(p) = 0 for the inert half of the primes; their
    angles theta_p (a(p) = 2 p^{(k-1)/2} cos theta_p) have E[cos^2] = 1/4, E[cos^4] = 3/16. Delta is
    not CM: tau(p) != 0 here, and Sato-Tate gives E[cos^2] = 1/4, E[cos^4] = 1/8.
(E) 1/Delta = q^{-1} prod (1 - q^n)^{-24}: the partition function of 24 independent vibrating
    oscillators (the bosonic string's transverse modes). Its coefficients grow like e^{4 pi sqrt n},
    an entropy S = log(degeneracy) ~ 4 pi sqrt n (Hardy-Ramanujan/Rademacher, Cardy).
(F) Two different 12s: musical 12 from the convergent 7/12 of log_2(3/2); modular 12 from
    zeta(-1) = -1/12, the weight of Delta, and SL(2, Z)^ab = Z/12 (from memory).
(G) "The critical line as maximal balance": RH <=> M(x) = sum_{n<=x} mu(n) = O(x^{1/2+eps}),
    square-root cancellation as for a random walk. M(x)/sqrt x stays bounded here.

Output of 20 Nov 2026:
(A) total mass 1; the mass in |x| < 0.05 goes 0.10, 0.28, 0.74, 0.9996 as t = 10^-1 ... 10^-4, and
    K(0) = 1/sqrt(4 pi t) to the digits shown.
(B) Up to 10^7: 0.49984 of the primes split in Q(i), 0.49986 in Q(sqrt -3), and 0.24980 in Q(zeta_12);
    the classes 1, 5, 7, 11 mod 12 are each about 0.25. pi(x;4,3) leads at 99.947% of the primes,
    with the first reversal at 26861; pi(x;3,2) leads at every prime up to 10^7.
(C) Both convolution identities hold for n <= 1500.
(D) For 32a and 27a, a(p) = 0 at every inert p; E[cos^2] ~ 0.248 and E[cos^4] ~ 0.185 (3/16).
    For Delta, no tau(p) = 0 for p < 3000; E[cos^2] = 0.239 and E[cos^4] = 0.116 (Sato-Tate 1/8).
(E) log p_24(n) / (4 pi sqrt n) = 0.74, 0.82, 0.86, 0.89 at n = 100 ... 1200. The prefactor
    p_24(n) n^(27/4) e^(-4 pi sqrt n) rises slowly (0.20 ... 0.49), towards 1/sqrt 2 if memory of
    the asymptotic is right.
(F) The convergents of log_2(3/2) include 7/12 and 31/53; the Pythagorean comma is 1.013643;
    zeta(-1) = -1/12.
(G) M(2*10^6) = -247 and max |M(x)|/sqrt x = 0.567.
"""
import cmath
import math

import mpmath as mp

print("=" * 72)
print("(A) the heat kernel on the circle tends to the Dirac comb")
for t in (1e-1, 1e-2, 1e-3, 1e-4):
    K = lambda x: 1 + 2 * sum(math.exp(-4 * math.pi ** 2 * n * n * t) * math.cos(2 * math.pi * n * x)
                              for n in range(1, 400))
    eps = 0.05
    xs = [i / 4000 - 0.5 for i in range(4000)]
    tot = sum(K(x) for x in xs) / 4000
    near = sum(K(x) for x in xs if abs(x) < eps) / 4000
    print(f"  t = {t:g}: total mass {tot:.6f}, mass in |x| < {eps}: {near:.6f}, K(0) = {K(0):.2f}"
          f" (1/sqrt(4 pi t) = {1 / math.sqrt(4 * math.pi * t):.2f})")

print("=" * 72)
print("(B) splitting in Q(i), Q(sqrt -3), Q(zeta_12); Chebyshev's bias")
X = 10 ** 7
sieve = bytearray([1]) * (X + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(X ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, X + 1, i)))
primes = [p for p in range(5, X + 1) if sieve[p]]
cnt12 = {1: 0, 5: 0, 7: 0, 11: 0}
for p in primes:
    cnt12[p % 12] += 1
n = len(primes)
print(f"  primes 5 <= p <= 10^7: {n}")
print(f"  split in Q(i) (p = 1 mod 4): {(cnt12[1] + cnt12[5]) / n:.5f}")
print(f"  split in Q(sqrt -3) (p = 1 mod 3): {(cnt12[1] + cnt12[7]) / n:.5f}")
print(f"  split in Q(zeta_12) (p = 1 mod 12): {cnt12[1] / n:.5f};  classes 1, 5, 7, 11 mod 12:",
      [round(cnt12[r] / n, 5) for r in (1, 5, 7, 11)])
d4 = d3 = 0
lead4 = lead3 = 0
first4 = None
for p in [2, 3] + primes:
    if p % 4 == 3:
        d4 += 1
    elif p % 4 == 1:
        d4 -= 1
    if p % 3 == 2:
        d3 += 1
    elif p % 3 == 1:
        d3 -= 1
    if d4 > 0:
        lead4 += 1
    elif d4 < 0 and first4 is None:
        first4 = p
    if d3 > 0:
        lead3 += 1
tot = len(primes) + 2
print(f"  pi(x;4,3) > pi(x;4,1) at {lead4 / tot:.5f} of the primes x <= 10^7; first reversal at x = {first4}")
print(f"  pi(x;3,2) > pi(x;3,1) at {lead3 / tot:.5f} of the primes x <= 10^7 (no reversal below 10^7)")

print("=" * 72)
print("(C) lattice theta coefficients as Dirichlet convolutions")


def chi4(m):
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)


def chi3(m):
    return 0 if m % 3 == 0 else (1 if m % 3 == 1 else -1)


M = 1500
B = int(math.isqrt(4 * M)) + 3
r2 = [0] * (M + 1)
rA = [0] * (M + 1)
for a in range(-B, B + 1):
    for b in range(-B, B + 1):
        v = a * a + b * b
        if v <= M:
            r2[v] += 1
        w = a * a + a * b + b * b
        if w <= M:
            rA[w] += 1
ok2 = all(r2[m] == 4 * sum(chi4(d) for d in range(1, m + 1) if m % d == 0) for m in range(1, M + 1))
okA = all(rA[m] == 6 * sum(chi3(d) for d in range(1, m + 1) if m % d == 0) for m in range(1, M + 1))
print(f"  r_Z2(n) = 4 (1 * chi_-4)(n) for n <= {M}: {ok2};  r_A2(n) = 6 (1 * chi_-3)(n): {okA}")

print("=" * 72)
print("(D) CM forms (Gaussian, Eisenstein) versus Ramanujan's Delta")
NT = 20000


def eta_quot(parts, shift, nt):
    poly = [0] * (nt + 1)
    poly[0] = 1
    for d, r in parts:
        for m in range(1, nt // d + 1):
            e = d * m
            for _ in range(r):
                for i in range(nt, e - 1, -1):
                    poly[i] -= poly[i - e]
    return [0] * shift + poly[: nt + 1 - shift]


f32 = eta_quot([(4, 2), (8, 2)], 1, NT)       # q prod (1-q^{4n})^2 (1-q^{8n})^2
f27 = eta_quot([(3, 2), (9, 2)], 1, NT)       # q prod (1-q^{3n})^2 (1-q^{9n})^2
ND = 3000
delta = eta_quot([(1, 24)], 1, ND)


def moments(a, k, ps):
    c2 = c4 = 0
    zeros = 0
    for p in ps:
        x = a[p] / (2 * p ** ((k - 1) / 2))
        c2 += x * x
        c4 += x ** 4
        zeros += (a[p] == 0)
    return c2 / len(ps), c4 / len(ps), zeros / len(ps)


ps = [p for p in primes if p < NT and p > 3]
for name, a, k, inert in (("32a  eta(4z)^2 eta(8z)^2 (CM by Z[i])", f32, 2, lambda p: p % 4 == 3),
                          ("27a  eta(3z)^2 eta(9z)^2 (CM by Z[rho])", f27, 2, lambda p: p % 3 == 2)):
    c2, c4, z = moments(a, k, ps)
    zi = all(a[p] == 0 for p in ps if inert(p))
    print(f"  {name}: a(p) = 0 at every inert p: {zi}; fraction of zeros {z:.4f};"
          f" E[cos^2] = {c2:.4f} (1/4), E[cos^4] = {c4:.4f} (3/16 = 0.1875)")
psd = [p for p in primes if p < ND]
c2, c4, z = moments(delta, 12, psd)
print(f"  Delta: tau(p) = 0 for no p < {ND}: {z == 0}; E[cos^2] = {c2:.4f} (1/4),"
      f" E[cos^4] = {c4:.4f} (Sato-Tate 1/8)")

print("=" * 72)
print("(E) 1/Delta as the partition function of 24 oscillators; entropy ~ 4 pi sqrt n")
NE = 1200
p24 = [0] * (NE + 1)
p24[0] = 1
for m in range(1, NE + 1):
    for _ in range(24):
        for i in range(m, NE + 1):
            p24[i] += p24[i - m]
for m in (100, 300, 600, 1200):
    S = math.log(p24[m])
    print(f"  n = {m}: log p_24(n) = {S:.3f}, 4 pi sqrt n = {4 * math.pi * math.sqrt(m):.3f},"
          f" ratio {S / (4 * math.pi * math.sqrt(m)):.4f},"
          f" p_24(n) n^(27/4) e^(-4 pi sqrt n) = {math.exp(S + 6.75 * math.log(m) - 4 * math.pi * math.sqrt(m)):.5f}")

print("=" * 72)
print("(F) two different 12s")
x = math.log2(1.5)
a, convs, h0, h1, k0, k1 = [], [], 0, 1, 1, 0
y = x
for _ in range(8):
    ai = int(math.floor(y))
    a.append(ai)
    h0, h1 = h1, ai * h1 + h0
    k0, k1 = k1, ai * k1 + k0
    convs.append(f"{h1}/{k1}")
    y = 1 / (y - ai)
print(f"  log_2(3/2) = {x:.6f} = [{a[0]}; {', '.join(map(str, a[1:]))}, ...], convergents {convs}")
print(f"  Pythagorean comma 3^12 / 2^19 = {3 ** 12 / 2 ** 19:.6f}")
print(f"  zeta(-1) = {mp.zeta(-1)}  (= -1/12); weight of Delta = 12")

print("=" * 72)
print("(G) the Mertens function: square-root cancellation")
XM = 2 * 10 ** 6
mu = [1] * (XM + 1)
isp = bytearray([1]) * (XM + 1)
for i in range(2, XM + 1):
    if isp[i]:
        for j in range(i, XM + 1, i):
            if j > i:
                isp[j] = 0
            mu[j] = -mu[j]
        ii = i * i
        for j in range(ii, XM + 1, ii):
            mu[j] = 0
Mx = 0
best = 0
for k in range(1, XM + 1):
    Mx += mu[k]
    if k >= 100:
        best = max(best, abs(Mx) / math.sqrt(k))
print(f"  M(2*10^6) = {Mx};  max_(100 <= x <= 2*10^6) |M(x)|/sqrt x = {best:.4f}")
