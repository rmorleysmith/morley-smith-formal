"""S69 stage 1(d): f_1 as a combination of eta quotients of level 144.

f_1 = sum_n a_n q^n, a_n = sum over primary alpha = a + b i (a odd, b even, a + b = 1 mod 4) of norm n
of omega_1(alpha) * conj(alpha), with omega_1 = zeta_8^{logF9(alpha mod 3)} (ThetaCoeffs.g1).
Values in Z[zeta_8]; zeta_8 + zeta_8^3 = sqrt(-2).

With E(z) = eta(3z)^2 eta(12z)^2 / eta(6z) = sum_{n >= 1} chi_{-3}(n) n q^{n^2} = q A_1(q^3) and
theta(z) = sum_{n in Z} q^{n^2}, the four products
    F1 = E(z) theta(36z),  F2 = E(4z) theta(9z),  F3 = E(z) theta(4z),  F4 = E(4z) theta(z)
are eta quotients of weight 2 and level 144, and
    f_1 = g + sqrt(-2) h,   g = F1 + 2 F2,   2h = F3 - F1 + 2 F4 - 2 F2.
Asserted here (exact integers / rationals):
  1. the identity of q-expansions to q^QMAX;
  2. E = q A_1(q^3) with A_1 = sum (3m+1) x^{3m^2+2m}, and E = eta(3z)^2 eta(12z)^2 / eta(6z);
  3. for each F_i: sum r = 4 (weight 2), Newman's congruences at N = 144, Ligozat's order >= 1 at every
     cusp c | 144 (so F_i is a cusp form on Gamma_1(144)), and character (prod delta^r / d) = (3/d) = chi_12;
  4. PARI: S_2^new(144, chi_12) has one Galois orbit, with coefficient field Q(sqrt -2), and its a_p equal
     those of f_1 for p < PMAX. So f_1 has level 144 (not 288 as first written in the S69 plan).

Run: python3 scripts/numerics/zeta12_f1_eta.py
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

import cypari2

QMAX = 2000
PMAX = 400
LOG9 = [0, 0, 4, 6, 1, 7, 2, 3, 5]


def z8pow(k):
    k %= 8
    v = [0, 0, 0, 0]
    v[k % 4] = 1 if k < 4 else -1
    return v


def z8mul(u, v):
    r = [0] * 8
    for i in range(4):
        for j in range(4):
            r[i + j] += u[i] * v[j]
    return [r[i] - r[i + 4] for i in range(4)]


# ---- f_1 from the lattice -----------------------------------------------------------------------
f1 = [[0] * 4 for _ in range(QMAX + 1)]
R = isqrt(QMAX) + 1
for a in range(-R, R + 1):
    for b in range(-R, R + 1):
        n = a * a + b * b
        if n > QMAX or a % 2 == 0 or b % 2 or (a - 1 + b) % 4 or (a % 3 == 0 and b % 3 == 0):
            continue
        v = z8mul(z8pow(LOG9[a % 3 + 3 * (b % 3)]), [a, 0, -b, 0])  # omega_1(alpha) * (a - b i)
        for t in range(4):
            f1[n][t] += v[t]
assert all(f1[n][2] == 0 and f1[n][1] == f1[n][3] for n in range(QMAX + 1))  # coefficients in Q(sqrt -2)
G = [f1[n][0] for n in range(QMAX + 1)]
H = [f1[n][1] for n in range(QMAX + 1)]


# ---- q-series ---------------------------------------------------------------------------------
def unary(f, scale=1):
    s = [0] * (QMAX + 1)
    for n in range(-R, R + 1):
        if scale * n * n <= QMAX:
            s[scale * n * n] += f(n)
    return s


def mul(s, t):
    r = [0] * (QMAX + 1)
    for i, x in enumerate(s):
        if x:
            for j in range(QMAX + 1 - i):
                if t[j]:
                    r[i + j] += x * t[j]
    return r


def eta_quotient(r):
    """prod eta(d z)^{r_d} as a q-series (the leading power sum d r_d / 24 must be an integer)."""
    lead = sum(d * e for d, e in r.items())
    assert lead % 24 == 0
    s = [0] * (QMAX + 1)
    s[0] = 1
    for d, e in r.items():
        for _ in range(abs(e)):
            for n in range(1, QMAX // d + 1):
                if e > 0:
                    for k in range(QMAX, d * n - 1, -1):
                        s[k] -= s[k - d * n]
                else:
                    for k in range(d * n, QMAX + 1):
                        s[k] += s[k - d * n]
    L = lead // 24
    return [0] * L + s[:QMAX + 1 - L]


chi3 = lambda n: [0, 1, -1][n % 3]
E = [x // 2 for x in unary(lambda n: chi3(n) * n)]          # sum_{n >= 1} chi_{-3}(n) n q^{n^2}
A1 = [0] * (QMAX + 1)
for m in range(-R, R + 1):
    if 3 * m * m + 2 * m <= QMAX:
        A1[3 * m * m + 2 * m] += 3 * m + 1
EA = [0] * (QMAX + 1)
for k in range(QMAX + 1):
    if 3 * k + 1 <= QMAX:
        EA[3 * k + 1] = A1[k]
assert E == EA, 'E = q A_1(q^3)'
assert E == eta_quotient({3: 2, 12: 2, 6: -1}), 'E = eta(3z)^2 eta(12z)^2 / eta(6z)'
E4 = [0] * (QMAX + 1)
for k in range(QMAX // 4 + 1):
    E4[4 * k] = E[k]
th = lambda s: unary(lambda n: 1, s)
F = {1: mul(E, th(36)), 2: mul(E4, th(9)), 3: mul(E, th(4)), 4: mul(E4, th(1))}
assert G == [F[1][n] + 2 * F[2][n] for n in range(QMAX + 1)], 'g = F1 + 2 F2'
assert [2 * x for x in H] == [F[3][n] - F[1][n] + 2 * F[4][n] - 2 * F[2][n] for n in range(QMAX + 1)], \
    '2h = F3 - F1 + 2 F4 - 2 F2'
print(f'f_1 = g + sqrt(-2) h with g, h from F1..F4: checked to q^{QMAX}')


# ---- the eta-quotient criterion at N = 144 ----------------------------------------------------------
def addr(*rs):
    out = {}
    for r in rs:
        for d, e in r.items():
            out[d] = out.get(d, 0) + e
    return {d: e for d, e in out.items() if e}


Er = lambda s: {3 * s: 2, 6 * s: -1, 12 * s: 2}
THr = lambda s: {2 * s: 5, s: -2, 4 * s: -2}
RS = {1: addr(Er(1), THr(36)), 2: addr(Er(4), THr(9)), 3: addr(Er(1), THr(4)), 4: addr(Er(4), THr(1))}
N = 144
divN = [d for d in range(1, N + 1) if N % d == 0]
pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
for i, r in RS.items():
    assert all(N % d == 0 for d in r)
    assert sum(r.values()) == 4
    assert sum(d * e for d, e in r.items()) % 24 == 0 and sum((N // d) * e for d, e in r.items()) % 24 == 0
    orders = [Fr(N, 24) * sum(Fr(gcd(c, d) ** 2 * e, gcd(c, N // c) * c * d) for d, e in r.items()) for c in divN]
    assert min(orders) >= 1
    assert eta_quotient(r) == F[i], f'F{i} is the eta quotient'
    prod = 1
    for d, e in r.items():
        prod *= Fr(d) ** e
    for dd in range(1, 4 * N):
        if gcd(dd, N) == 1:
            num = prod.numerator * prod.denominator  # same Kronecker symbol as prod (squares of denominators)
            assert int(pari.kronecker(num, dd)) == int(pari.kronecker(3, dd)) == int(pari.kronecker(12, dd))
    print(f'F{i}: r = {dict(sorted(r.items()))}, Newman ok, min Ligozat order {min(orders)}, character chi_12')

# ---- PARI: the level is 144 -------------------------------------------------------------------------
mf = pari.mfinit([144, 2, 12], 0)
eig = pari.mfeigenbasis(mf)
assert len(eig) == 1 and int(pari.mfdim(mf)) == 2
co = pari.mfcoefs(eig[0], PMAX)
y = pari('y')
for p in range(5, PMAX):
    if pari.isprime(p):
        target = pari(f'Mod({G[p]} + {H[p]}*y, y^2 + 2)')
        c = co[p]
        assert c == target or c == pari.subst(pari.lift(target), y, -y) * pari('Mod(1, y^2+2)'), p
print(f'f_1 is the newform of S_2(144, chi_12) (coefficient field Q(sqrt -2)) at every p < {PMAX}')
