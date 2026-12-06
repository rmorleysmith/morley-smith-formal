"""S56 direction 4: the count of the hexagonal lattice by the pentagonal numbers.

Lean: tau-track/TauTrack/LatticeCounts/HexagonalCount.lean, LatticeCounts/LambertChi3.lean.

With P = prod (1 - x^n), Theta = sum over Z[w] of x^{N(beta)}, L = sum_N (sum_{d | N} chi_{-3}(d)) x^N,
D = sum_k (-1)^k k x^{k(3k-1)/2}:

 (1) P * Theta = P - 6 D        (pent_mul_thetaHex; lattice bijections)
 (2) P * L     = -D             (pent_mul_lamHex; z-derivative of the finite triple product)
 (3) Theta     = 1 + 6 L        (thetaHex_eq): r(N) = 6 sum_{d | N} chi_{-3}(d)
 (M) the two maps of (1): (m, t) = (-(c+k)/2, (c-k)/2) and (m, u) = ((c+k-1)/2, (c-k-1)/2).

Run: python3 scripts/numerics/s56_hex_count.py     (a few seconds)
"""
NM, R = 400, 90
pen = lambda c: c * (3 * c - 1) // 2
sg = lambda a: -1 if a % 2 else 1


def ser1(e, w):
    s = [0] * NM
    for c in range(-R, R):
        if 0 <= e(c) < NM:
            s[e(c)] += w(c)
    return s


def mul(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(NM)]


P = ser1(pen, sg)
D = ser1(pen, lambda k: sg(k) * k)
theta = [0] * NM
for u in range(-R, R):
    for v in range(-R, R):
        if u * u - u * v + v * v < NM:
            theta[u * u - u * v + v * v] += 1
chi = lambda n: (0, 1, -1)[n % 3]
L = [0] + [sum(chi(d) for d in range(1, N + 1) if N % d == 0) for N in range(1, NM)]
assert mul(P, theta) == [p - 6 * d for p, d in zip(P, D)], "(1)"
assert mul(P, L) == [-d for d in D], "(2)"
assert theta == [(1 if N == 0 else 0) + 6 * L[N] for N in range(NM)], "(3)"
r = range(-25, 25)
for c in r:
    for k in r:
        E = pen(c) + pen(k)
        if (c + k) % 2 == 0:
            m, t = -(c + k) // 2, (c - k) // 2
            assert 3 * m * m + m + 3 * t * t == E and 6 * m + 1 == 1 - 3 * (c + k)
        else:
            m, u = (c + k - 1) // 2, (c - k - 1) // 2
            assert 1 + 3 * m * m + 2 * m + 3 * u * (u + 1) == E and 2 * (3 * m + 1) == -(1 - 3 * (c + k))
print("(1) P Theta = P - 6D, (2) P L = -D, (3) Theta = 1 + 6L to x^%d; maps checked" % NM)

# ---- the same at i: sums of two squares (LatticeCounts/TwoSquares.lean, LatticeCounts/LambertChi4.lean) ----
#  T = sum (-1)^k x^{k(2k-1)}, D4 = sum (-1)^k k x^{k(2k-1)}, L4 = sum_N (sum_{d|N} chi_{-4}(d)) x^N
#  (4) T L4 = -D4   (5) T P(x^2) = P(x^4) P(x)   (6) T phi^2 = P(-x)^3 = T - 4 D4
#  (7) theta_s phi = theta_s(x^2)^2   (8) P(-x) P(x) P(x^4) = P(x^2)^3   (9) phi^2 = 1 + 4 L4
def expand(a, d):
    out = [0] * NM
    for i, x in enumerate(a):
        if d * i < NM:
            out[d * i] = x
    return out


p4 = lambda k: k * (2 * k - 1)
T = ser1(p4, sg)
D4 = ser1(p4, lambda k: sg(k) * k)
chi4 = lambda n: (0, 1, 0, -1)[n % 4]
L4 = [0] + [sum(chi4(d) for d in range(1, N + 1) if N % d == 0) for N in range(1, NM)]
phi = ser1(lambda t: t * t, lambda t: 1)
ths = ser1(lambda t: t * t, sg)
Pn = [(-1) ** n * c for n, c in enumerate(P)]
cube = lambda a: mul(a, mul(a, a))
phi2 = mul(phi, phi)
assert mul(T, L4) == [-d for d in D4], "(4)"
assert mul(T, expand(P, 2)) == mul(expand(P, 4), P), "(5)"
assert mul(T, phi2) == cube(Pn) == [t - 4 * d for t, d in zip(T, D4)], "(6)"
assert mul(ths, phi) == mul(expand(ths, 2), expand(ths, 2)), "(7)"
assert mul(Pn, mul(P, expand(P, 4))) == cube(expand(P, 2)), "(8)"
assert phi2 == [(1 if N == 0 else 0) + 4 * L4[N] for N in range(NM)], "(9)"
r2 = [0] * NM
for a in range(-R, R):
    for b in range(-R, R):
        if a * a + b * b < NM:
            r2[a * a + b * b] += 1
assert r2 == phi2
print("(4)-(9): at i, phi^2 = 1 + 4 L4 and r2(N) = 4 sum_{d | N} chi_{-4}(d), to x^%d" % NM)

