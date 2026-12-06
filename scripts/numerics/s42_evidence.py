"""S42 evidence (25 Nov 2026): the identities the S42 brief builds on, as assertions.

Standard library only; about a minute. Each block prints one line and asserts what it prints.

A. Siegel tower. The degree-two theta series of Z[i]: for T = (a b; b c),
     r(T) = #{(al, be) in Z[i]^2 : N al = a, N be = c, Re(al conj(be)) = b}
   is 0 unless det T = d^2, and then is the number of divisors of norm a of b + id, plus those of b - id
   (one term if d = 0). Degree two counts factorisations in Z[i].
B. Class groups. D = -20: r_{x^2+5y^2} +- r_{2x^2+2xy+3y^2} = 2 (1 * chi_-20), 2 (chi_-4 * chi_5).
   D = -23: theta_{x^2+xy+6y^2} - theta_{2x^2+xy+3y^2} = 2 eta(z) eta(23z).
C. Periods, 45 digits. varpi = pi / AGM(1, sqrt 2) (lemniscate constant, Gauss). For f = eta(4z)^6:
     L(f, 2) = varpi^2 / 8,   L(f, 1) = varpi^2 / (4 pi),   E_4(i) = 3 varpi^4 / pi^4
   (the last is Hurwitz's sum over Z[i] of al^-4 = varpi^4 / 15, since that sum is (pi^4/45) E_4(i)).
   L(f, s) is computed from f(-1/(16z)) = i (4z)^3 f(z), which follows from eta(-1/z) = sqrt(z/i) eta(z).
D. Characters of mu_4^m on the Fermat quartic x_1^4 + ... + x_m^4 = 0: a in {1,2,3}^m, sum = 0 mod 4,
   counted by <a> = sum/4. Surface: 1, 19, 1. Fourfold: 21, 141, 21.
E. The Fermat quartic fourfold Y in P^5. The 960 planes x_a = zeta x_b (three pairs, zeta^4 = -1), with
   P.P = 7, P.P' = -2 along a line, 1 at a point, 0 if disjoint:
     rank 142 = 1 + 141, positive definite, every row sums to 240 (sum of the planes = 240 h^2);
     Gal(Q(zeta_8)/Q) acts with character (142, 0, 42, 0) = 46.1 + 46 chi_-4 + 25 chi_8 + 25 chi_-8,
     so the planes give 46 / 92 / 142 classes over Q / Q(i) / Q(zeta_8);
     for every odd p < 200:
       #Y(F_p) = 1 + p + p^2 + p^3 + p^4 + p^2 (t(p) - 1) + s(p) p a_p(f),
     t = 142, 0, 42, 0 and s = 21, 0, 9, 0 for p = 1, 3, 5, 7 mod 8.
   So H^4(Y) = (plane classes) + 15 T(-1) + 6 T(-1) x chi_8, T the transcendental part of the Fermat
   quartic surface, and L(H^4(Y), s) has a pole of order 46 / 92 / 142 at s = 3.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
from math import isqrt

# ---------------------------------------------------------------- A. degree-two theta of Z[i]
def gauss_of_norm(n):
    r = isqrt(n)
    return [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if x * x + y * y == n]

def divides(al, ga):
    (x, y), (u, v) = al, ga
    n = x * x + y * y
    return (u * x + v * y) % n == 0 and (v * x - u * y) % n == 0

BOUND = 25
tested = 0
vectors = {n: gauss_of_norm(n) for n in range(1, BOUND + 1)}
for a in range(1, BOUND + 1):
    for c in range(1, BOUND + 1):
        for b in range(-BOUND, BOUND + 1):
            det = a * c - b * b
            if det < 0:
                continue
            brute = sum(1 for (x, y) in vectors[a] for (u, v) in vectors[c] if x * u + y * v == b)
            d = isqrt(det)
            if d * d != det:
                pred = 0
            elif d == 0:
                pred = sum(1 for al in vectors[a] if divides(al, (b, 0)))
            else:
                pred = sum(1 for al in vectors[a] for s in (1, -1) if divides(al, (b, s * d)))
            assert brute == pred, (a, b, c, brute, pred)
            tested += 1
print(f"A. degree-two theta of Z[i] = Gaussian divisor counts: {tested} matrices T, entries <= {BOUND}")

# ---------------------------------------------------------------- B. class groups
NB = 300
def rep(A, B, C):
    r = [0] * (NB + 1)
    R = isqrt(4 * NB) + 2
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            n = A * x * x + B * x * y + C * y * y
            if 0 <= n <= NB:
                r[n] += 1
    return r

def chi_m4(n): return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
def chi_5(n): return (0, 1, -1, -1, 1)[n % 5]
def conv(f, g, n): return sum(f(d) * g(n // d) for d in range(1, n + 1) if n % d == 0)

q0, q1 = rep(1, 0, 5), rep(2, 2, 3)
for n in range(1, NB + 1):
    assert q0[n] + q1[n] == 2 * conv(lambda d: chi_m4(d) * chi_5(d), lambda d: 1, n), n
    assert q0[n] - q1[n] == 2 * conv(chi_m4, chi_5, n), n
r0, r1 = rep(1, 1, 6), rep(2, 1, 3)
pr = [0] * (NB + 1); pr[0] = 1
for k in list(range(1, NB + 1)) + [23 * k for k in range(1, NB // 23 + 1)]:
    for i in range(NB, k - 1, -1):
        pr[i] -= pr[i - k]
eta23 = [0] + pr[:NB]                                   # eta(z) eta(23z) = q prod (1-q^n)(1-q^23n)
assert all(r0[n] - r1[n] == 2 * eta23[n] for n in range(1, NB + 1))
print(f"B. D = -20 (genus characters) and D = -23 (theta difference = 2 eta(z)eta(23z)): n <= {NB}")

# ---------------------------------------------------------------- C. periods
getcontext().prec = 60
D = Decimal
def agm(a, b):
    for _ in range(12):
        a, b = (a + b) / 2, (a * b).sqrt()
    return a
def compute_pi():                                        # Gauss-Legendre
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(8):
        an = (a + b) / 2
        b = (a * b).sqrt(); t -= p * (a - an) ** 2; a = an; p *= 2
    return (a + b) ** 2 / (4 * t)
PI = compute_pi()
VARPI = PI / agm(D(1), D(2).sqrt())
assert abs(VARPI - D("2.62205755429211981046483958989111941368275495143162")) < D(10) ** -45

NC = 240; MC = NC // 4
e = [0] * (MC + 1); e[0] = 1
for _ in range(6):
    for n in range(1, MC + 1):
        for i in range(MC, n - 1, -1):
            e[i] -= e[i - n]
coef = {4 * k + 1: e[k] for k in range(MC) if e[k]}     # eta(4z)^6 = sum coef[n] q^n
def L_eta(s):                                            # s = 1 or 2; Fricke sign +1, level 16, weight 3
    tot = D(0)
    for n, an in coef.items():
        x = PI * n / 2
        ex = (-x).exp()
        g = {1: ex, 2: (1 + x) * ex}                     # Gamma(1, x), Gamma(2, x)
        tot += an * ((2 * PI * n) ** (-s) * g[s] + D(4) ** (3 - 2 * s) * (2 * PI * n) ** (s - 3) * g[3 - s])
    return (2 * PI) ** s * tot                           # Gamma(1) = Gamma(2) = 1
L1, L2 = L_eta(1), L_eta(2)
assert abs(L2 - VARPI ** 2 / 8) < D(10) ** -45, L2
assert abs(L1 - VARPI ** 2 / (4 * PI)) < D(10) ** -45, L1
qi = (-2 * PI).exp()                                     # q at z = i
E4i = 1 + 240 * sum(sum(d ** 3 for d in range(1, n + 1) if n % d == 0) * qi ** n for n in range(1, 40))
assert abs(E4i - 3 * VARPI ** 4 / PI ** 4) < D(10) ** -45, E4i
print(f"C. L(eta(4z)^6, 2) = varpi^2/8 = {str(L2)[:22]}..., L(., 1) = varpi^2/(4 pi), "
      f"E_4(i) = 3 varpi^4/pi^4: 45 digits")

# ---------------------------------------------------------------- D. characters
def hodge_counts(m):
    cnt = {}
    for t in product((1, 2, 3), repeat=m):
        if sum(t) % 4 == 0:
            cnt[sum(t) // 4] = cnt.get(sum(t) // 4, 0) + 1
    return [cnt[k] for k in sorted(cnt)]
assert hodge_counts(4) == [1, 19, 1] and hodge_counts(6) == [21, 141, 21]
print("D. characters by Hodge type: surface 1, 19, 1; fourfold 21, 141, 21")

# ---------------------------------------------------------------- E. the fourfold
Q = 17; ROOTS = (2, 8, 15, 9)                            # zeta_8^odd mod 17; 2 has order 8
def matchings(S):
    if not S:
        yield []
        return
    for i in range(1, len(S)):
        for m in matchings(S[1:i] + S[i + 1:]):
            yield [(S[0], S[i])] + m
MATCH = list(matchings(list(range(6))))
keys = [(mi, z) for mi in range(15) for z in product(ROOTS, repeat=3)]
index = {k: i for i, k in enumerate(keys)}
def steps(mi, z):                                        # x_a = z x_b on each pair
    st = {}
    for (a, b), zz in zip(MATCH[mi], z):
        st[a] = (b, zz); st[b] = (a, pow(zz, Q - 2, Q))
    return st
planes = [steps(*k) for k in keys]
n = len(planes)
assert n == 960
def common_dim(P, R):                                    # dim of the intersection of the two 3-spaces
    seen = 0; k = 0
    for v in range(6):
        if seen >> v & 1:
            continue
        w, prod = v, 1
        while True:
            seen |= 1 << w
            w2, c = P[w]; seen |= 1 << w2; prod = prod * c % Q
            w, c = R[w2]; prod = prod * c % Q
            if w == v:
                break
        k += (prod == 1)
    return k
VAL = {3: 7, 2: -2, 1: 1, 0: 0}
G = [[0] * n for _ in range(n)]
for i in range(n):
    for j in range(i, n):
        G[i][j] = G[j][i] = VAL[common_dim(planes[i], planes[j])]
assert all(sum(row) == 240 for row in G)
PM = (1 << 61) - 1
piv = []; basis = []
for i in range(n):
    v = [x % PM for x in G[i]]
    for c, r in piv:
        f = v[c]
        if f:
            v = [(x - f * y) % PM for x, y in zip(v, r)]
    c = next((c for c, x in enumerate(v) if x), None)
    if c is not None:
        inv = pow(v[c], PM - 2, PM); piv.append((c, [x * inv % PM for x in v])); basis.append(i)
r = len(basis)
assert r == 142, r                                       # rank mod p <= rank <= 142 (Hodge classes)
B = [[Fraction(G[i][j]) for j in basis] for i in basis]
for k in range(r):                                       # exact LDL^T: all pivots positive
    d = B[k][k]
    assert d > 0, (k, d)
    for i in range(k + 1, r):
        f = B[i][k] / d
        if f:
            Bi, Bk = B[i], B[k]
            for j in range(k + 1, r):
                Bi[j] -= f * Bk[j]
A = [[G[i][j] % PM for j in basis] + [1 if a == b else 0 for b in range(r)] for a, i in enumerate(basis)]
for c in range(r):                                       # inverse of the basis Gram matrix mod PM
    p = next(i for i in range(c, r) if A[i][c]); A[c], A[p] = A[p], A[c]
    inv = pow(A[c][c], PM - 2, PM); A[c] = [x * inv % PM for x in A[c]]
    for i in range(r):
        if i != c and A[i][c]:
            f = A[i][c]; A[i] = [(x - f * y) % PM for x, y in zip(A[i], A[c])]
Ginv = [row[r:] for row in A]
def galois(k, i):                                        # zeta -> zeta^k
    mi, z = keys[i]
    return index[(mi, tuple(pow(t, k, Q) for t in z))]
trace = {}
for k in (1, 3, 5, 7):
    t = 0
    for a in range(r):
        img = galois(k, basis[a])
        t = (t + sum(Ginv[a][b] * G[basis[b]][img] for b in range(r))) % PM
    trace[k] = t if t < PM // 2 else t - PM
assert trace == {1: 142, 3: 0, 5: 42, 7: 0}, trace
over = {"Q": sum(trace.values()) // 4, "Q(i)": (trace[1] + trace[5]) // 2, "Q(zeta_8)": trace[1]}
assert over == {"Q": 46, "Q(i)": 92, "Q(zeta_8)": 142}
mult = {name: sum(trace[k] * ch[j] for j, k in enumerate((1, 3, 5, 7))) // 4
        for name, ch in {"1": (1, 1, 1, 1), "chi_-4": (1, -1, 1, -1),
                         "chi_8": (1, -1, -1, 1), "chi_-8": (1, 1, -1, -1)}.items()}
assert mult == {"1": 46, "chi_-4": 46, "chi_8": 25, "chi_-8": 25}

def count_points(p):                                     # #Y(F_p), by convolving the law of x^4
    dist = [0] * p
    for x in range(p):
        dist[pow(x, 4, p)] += 1
    cur = [0] * p; cur[0] = 1
    for _ in range(6):
        nxt = [0] * p
        for u, cu in enumerate(cur):
            if cu:
                for v, dv in enumerate(dist):
                    if dv:
                        nxt[(u + v) % p] += cu * dv
        cur = nxt
    return (cur[0] - 1) // (p - 1)
def a_p(p):                                              # psi(pi) + psi(pibar), S41 stage 3
    if p % 4 == 3:
        return 0
    for b in range(0, isqrt(p) + 1, 2):
        a = isqrt(p - b * b)
        if a * a == p - b * b and a % 2:
            return 2 * (a * a - b * b)
    raise AssertionError(p)
SIGN = {1: 21, 3: 0, 5: 9, 7: 0}
primes = [p for p in range(3, 200) if all(p % d for d in range(2, isqrt(p) + 1))]
for p in primes:
    k = p % 8
    lhs = count_points(p)
    rhs = 1 + p + p ** 2 + p ** 3 + p ** 4 + p * p * (trace[k] - 1) + SIGN[k] * p * a_p(p)
    assert lhs == rhs, (p, lhs, rhs)
print(f"E. fourfold: 960 planes, rank 142, positive definite, sum = 240 h^2; Galois character "
      f"(142, 0, 42, 0); classes {over['Q']} / {over['Q(i)']} / {over['Q(zeta_8)']} over Q / Q(i) / "
      f"Q(zeta_8); point counts exact at {len(primes)} primes p < 200")
print("all S42 evidence assertions passed")
