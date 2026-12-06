#!/usr/bin/env python3
"""S56 stage 3: the traces of Frobenius on H^k(E^n) = Lambda^k(H^1(E)^{+n}) as the coefficients of
(1 + A t + N t^2)^n, in terms of the rungs tr(m) = u^m + v^m, against the Hodge counts.

Checks (exact integers / fractions, asserting):
 (K1) [t^k](1 + At + Nt^2)^n in rungs, k even and k odd, n <= 7, a grid of (A, N);
 (K2) n = 4 written out; the rank [t^k] at (A, N) = (2, 1) is C(2n, k); A = 0; the point count;
 (K3) at i (y^2 = x^3 - x) and at rho (y^2 + y = x^3): a_p by counting points, the lattice point,
      rung_k(p) = 2 tr_k(a_p, p), and 2[t^2], 2[t^4] of E^4 in the rungs; a_p = 0 at inert primes;
 (K4) the model of an inert Frobenius, F = sqrt(-p) R with R a reflection anticommuting with J, on
      the classes killed by J in Lambda^2 and Lambda^4 of Q^8: the split of 16 and of 36 by the sign
      of Lambda^k R, and the classes killed by sl_2 (the counts 10, 20 of E^4 without CM).
"""
from fractions import Fraction
from itertools import combinations
from math import comb

def tr(m, A, N):
    a, b = 2, A
    if m == 0: return a
    for _ in range(m - 1):
        a, b = b, A * b - N * a
    return b

def polypow(n, A, N):
    p = [1]
    for _ in range(n):
        q = [0] * (len(p) + 2)
        for i, c in enumerate(p):
            q[i] += c; q[i + 1] += A * c; q[i + 2] += N * c
        p = q
    return p

# (K1), (K2)
for n in range(0, 8):
    for A in range(-5, 6):
        for N in (-3, 1, 2, 5, 13):
            P = polypow(n, A, N)
            for k in range(0, 2 * n + 1):
                if k % 2 == 0:
                    q = k // 2
                    v = comb(n, q) ** 2 * N ** q + sum(
                        comb(n, q - e) * comb(n, q + e) * N ** (q - e) * tr(2 * e, A, N)
                        for e in range(1, q + 1))
                else:
                    q = k // 2
                    v = sum(comb(n, q - d) * comb(n, q + 1 + d) * N ** (q - d) * tr(2 * d + 1, A, N)
                            for d in range(0, q + 1))
                assert P[k] == v, (n, k, A, N)
            assert sum((-1) ** k * P[k] for k in range(2 * n + 1)) == (1 - A + N) ** n
        P = polypow(n, 0, 7)
        for k in range(2 * n + 1):
            assert P[k] == (comb(n, k // 2) * 7 ** (k // 2) if k % 2 == 0 else 0)
    assert polypow(n, 2, 1) == [comb(2 * n, k) for k in range(2 * n + 1)]
for A in range(-6, 7):
    for N in (1, 2, 5, 13):
        P = polypow(4, A, N)
        t = lambda m: tr(m, A, N)
        assert P[1] == 4 * t(1) and P[2] == 16 * N + 6 * t(2)
        assert P[3] == 24 * N * t(1) + 4 * t(3)
        assert P[4] == 36 * N ** 2 + 16 * N * t(2) + t(4)
        assert P[6] == 16 * N ** 3 + 6 * N ** 2 * t(2) and P[8] == N ** 4
print("(K1), (K2) ok")

# (K3)
def primes(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** 0.5) + 1))]

def ap_i(p):   # y^2 = x^3 - x, affine points + 1
    sq = {}
    for y in range(p): sq[y * y % p] = sq.get(y * y % p, 0) + 1
    return p - sum(sq.get((x ** 3 - x) % p, 0) for x in range(p))

def ap_rho(p):  # y^2 + y = x^3
    cnt = {}
    for y in range(p): cnt[(y * y + y) % p] = cnt.get((y * y + y) % p, 0) + 1
    return p - sum(cnt.get(x ** 3 % p, 0) for x in range(p))

for p in primes(200):
    if p % 4 == 1:
        pts = [(m, k) for m in range(-20, 21) for k in range(-20, 21)
               if m * m + 4 * k * k == p and (m + 1 - 2 * k) % 4 == 0]
        assert len(pts) == 2
        a = ap_i(p)
        r = lambda j: sum(tr(j, -2 * m, p) for (m, k) in pts)
        assert all(r(j) == 2 * tr(j, a, p) for j in range(0, 9))
        P = polypow(4, a, p)
        assert 2 * P[2] == 32 * p + 6 * r(2)
        assert 2 * P[4] == 72 * p ** 2 + 16 * p * r(2) + r(4)
        assert sum((-1) ** k * P[k] for k in range(9)) == (p + 1 - a) ** 4
    else:
        assert ap_i(p) == 0
    if p % 3 == 1:
        pts = [(A, B) for A in range(-60, 61) for B in range(-12, 13)
               if A * A + 27 * B * B == 4 * p and A % 3 == 2]
        assert len(pts) == 2
        a = ap_rho(p)
        r = lambda j: sum(tr(j, A, p) for (A, B) in pts)
        assert all(r(j) == 2 * tr(j, a, p) for j in range(0, 9))
        P = polypow(4, a, p)
        assert 2 * P[2] == 32 * p + 6 * r(2)
        assert 2 * P[4] == 72 * p ** 2 + 16 * p * r(2) + r(4)
    else:
        assert ap_rho(p) == 0
print("(K3) ok")

# (K4) Lambda^k of Q^8 = (Q^2)^4, basis e_S, S a k-subset of {0..7}; index 2a, 2a+1 in copy a.
def rank(rows):
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][c]
        rows[rk] = [x / pv for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def derivation(k, img):
    """Matrix (dict col -> {row: coeff}) of the derivation of the endomorphism e_i -> sum img[i][j] e_j."""
    basis = list(combinations(range(8), k))
    idx = {S: n for n, S in enumerate(basis)}
    cols = []
    for S in basis:
        col = {}
        for pos, i in enumerate(S):
            for j, c in img[i].items():
                T = list(S); T[pos] = j
                if len(set(T)) < k: continue
                # sort with sign
                sign = 1
                T2 = T[:]
                for a in range(k):
                    for b in range(k - 1 - a):
                        if T2[b] > T2[b + 1]:
                            T2[b], T2[b + 1] = T2[b + 1], T2[b]; sign = -sign
                col[idx[tuple(T2)]] = col.get(idx[tuple(T2)], 0) + sign * c
        cols.append(col)
    return basis, cols

J = {}; E = {}; Fm = {}
for a in range(4):
    J[2 * a] = {2 * a + 1: 1}; J[2 * a + 1] = {2 * a: -1}      # J e0 = e1, J e1 = -e0
    E[2 * a] = {}; E[2 * a + 1] = {2 * a: 1}                    # raising
    Fm[2 * a] = {2 * a + 1: 1}; Fm[2 * a + 1] = {}              # lowering
signR = lambda S: (-1) ** sum(1 for i in S if i % 2 == 1)       # R = diag(1, -1) on each Q^2

def nullity_on(cols_list, sel, nrows):
    """dim of the common kernel of the maps restricted to the span of the basis vectors in sel."""
    if not sel: return 0
    rows = []
    for cols in cols_list:
        M = [[Fraction(0)] * len(sel) for _ in range(nrows)]
        for cnum, s in enumerate(sel):
            for r, c in cols[s].items(): M[r][cnum] = Fraction(c)
        rows += M
    return len(sel) - rank(rows)

out = {}
for k in (2, 4):
    basis, DJ = derivation(k, J)
    _, DE = derivation(k, E)
    _, DF = derivation(k, Fm)
    n = len(basis)
    plus = [s for s in range(n) if signR(basis[s]) == 1]
    minus = [s for s in range(n) if signR(basis[s]) == -1]
    allb = list(range(n))
    hodge = nullity_on([DJ], allb, n)
    hp, hm = nullity_on([DJ], plus, n), nullity_on([DJ], minus, n)
    sl2 = nullity_on([DE, DF], allb, n)
    sp, sm = nullity_on([DE, DF], plus, n), nullity_on([DE, DF], minus, n)
    out[k] = (n, len(plus), len(minus), hodge, hp, hm, sl2, sp, sm)
    print(f"Lambda^{k}: dim {n}; Lambda^kR = +1 on {len(plus)}, -1 on {len(minus)}; "
          f"killed by J: {hodge} = {hp} (+) + {hm} (-); killed by sl2: {sl2} = {sp} (+) + {sm} (-)")
# Frobenius at an inert prime acts on Lambda^{2q} as (-p)^q Lambda^{2q}R.
# q = 1: +p where Lambda^2R = -1; q = 2: +p^2 where Lambda^4R = +1.
assert out[2] == (28, 12, 16, 16, 6, 10, 10, 0, 10)
assert out[4] == (70, 38, 32, 36, 21, 15, 20, 20, 0)
print("(K4) ok: on H^2 the 16 classes split 10 (+p) + 6 (-p); on H^4 the 36 split 21 (+p^2) + 15 (-p^2);")
print("          the classes killed by sl2 are the 10, and 20 of the 21")
print("s56_kunneth: all checks pass")
