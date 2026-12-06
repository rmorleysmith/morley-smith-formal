#!/usr/bin/env python3
"""S65 F7: the local Siegel series of genus two at bad primes, by two lattice moves.

Run with python3.  Every check asserts.  About 6 s.

S_T(p^j) = sum_{(b, c, x) mod p^j, plCond} e((mb + nc + rx)/p^j), T = (n, r, m) (as in
SingularSeries/PluckerSingularSeries.lean), L_p(T, X) = sum_j S_T(p^j) X^j.  With g = diag(1, p),
T[g] = (n, pr, p^2 m) (the form on the index-p sublattice {y = 0 mod p}).

K1  the sublattice move (p not | n): L_p(T[g], X) = p^3 X^2 L_p(T, X) + (1 - X)(1 - p^2 X^2),
    i.e. S_{T[g]}(p^j) = p^3 S_T(p^{j-2}) + (1, -1, -p^2, p^2, 0, ...)_j      (p = 2, 3, 5)
K2  the content move (p not | n): L_p(pT, X) = p^2 X L_p(T, X) + L_p(T[g], X)    (p = 2, 3, 5)
K3  the moves generate Kaufhold's polynomial: for odd p every T reduces (mod p^J, by x -> x + ty)
    to p^a (n, 0, p^{2b + d} m0), p not | n m0, d in {0, 1}; from the good factor (1 - X)(1 + chi p X)
    (d = 0) or the ramified factor (1 - X)(1 - p^2 X^2) (d = 1), b sublattice moves and a content
    moves give L_p(T, X), equal to the brute-force sums and to
    (1 - X)(1 - p^2 X^2)/(1 - chi p X) * F_p(T, X) with Kaufhold's F_p      (p = 3, 5)
K4  at X = p^{-k} the sublattice move is Cohen's recursion: with
    c_b = sigma_{2k-3}(p^b) - chi p^{k-2} sigma_{2k-3}(p^{b-1}) (the p-part of the divisor sum in
    H(k - 1, N)), G_b(p^{-k}) = p^{(3 - 2k) b} c_b and G_{b+1} = (1 - chi p X) + p^3 X^2 G_b.
K5  the root count (p not | n, every p): L_p(T, X) = (1 - X)(1 - pX) sum_K N_T(p^K) (pX)^K with
    N_T(p^K) = #{t mod p^K : n t^2 + r t + m = 0}; for odd p, N_T(p^K) = #{z mod p^K : z^2 = Delta}
    (p = 2, 3, 5; Delta = 0 included)  (SingularSeries/PluckerRootCount.lean)
"""
from functools import lru_cache

import numpy as np
import sympy as sp

X = sp.symbols('X')


@lru_cache(None)
def S(T, p, j):
    if j < 0:
        return 0
    if j == 0:
        return 1
    n, r, m = T
    q = p ** j
    a = np.arange(q, dtype=np.int64)
    b, c, x = np.meshgrid(a, a, a, indexing='ij')
    F = b * c - x * x
    cond = (F % q == 0) & ~((b % p == 0) & (c % p == 0) & (x % p == 0) & (F % (p * q) == 0))
    ell = (m * b + n * c + r * x) % q
    z = np.exp(2j * np.pi * ell[cond] / q).sum()
    v = round(z.real)
    assert abs(z - v) < 1e-6
    return v


def Lpoly(T, p, J):
    return sp.expand(sum(S(T, p, j) * X ** j for j in range(J + 1)))


JMAX = {2: 6, 3: 4, 5: 3}


def trunc(f, J):
    P = sp.Poly(sp.expand(f), X)
    return sp.expand(sum(P.coeff_monomial(X ** j) * X ** j for j in range(J + 1)))


# K1, K2
for p, J in JMAX.items():
    for T in [(1, 0, 1), (1, 1, 1), (1, 0, p), (1, 1, p), (1, 0, p * p), (1, p, p * p), (3, 1, 5), (2, 1, 5),
              (1, 0, -1), (1, 1, -1), (4, 3, 7)]:
        if T[0] % p == 0:
            continue
        Tg = (T[0], p * T[1], p * p * T[2])
        pT = tuple(p * t for t in T)
        L, Lg, Lp = Lpoly(T, p, J), Lpoly(Tg, p, J), Lpoly(pT, p, J)
        assert sp.expand(Lg - trunc(p ** 3 * X ** 2 * L + (1 - X) * (1 - p * p * X * X), J)) == 0, (p, T)
        assert sp.expand(Lp - trunc(p * p * X * L + Lg, J)) == 0, (p, T)
print("K1 sublattice move L(T[g]) = p^3 X^2 L(T) + (1 - X)(1 - p^2 X^2)  (p = 2, 3, 5)  [ok]")
print("K2 content move L(pT) = p^2 X L(T) + L(T[g])  (p = 2, 3, 5)  [ok]")


# K3: reduction and Kaufhold
def vp(a, p):
    if a == 0:
        return 99
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def moves(T, p):
    """L_p(T, X) from the base factors by the two moves (odd p, 4nm - r^2 != 0)."""
    n, r, m = T
    a = min(vp(n, p), vp(r, p), vp(m, p))
    n, r, m = n // p ** a, r // p ** a, m // p ** a
    if n % p == 0:                     # make p not | n by (x, y) -> (x + y, y) or swap
        n, r, m = (m, r, n) if m % p else (n + r + m, r + 2 * n, m)
    Delta = r * r - 4 * n * m
    e = vp(Delta, p)
    bb, d = divmod(e, 2)
    chi = int(sp.jacobi_symbol((Delta // p ** e) % p, p)) if d == 0 else 0
    base = (1 - X) * (1 + chi * p * X) if d == 0 else (1 - X) * (1 - p * p * X * X)
    sub = (1 - X) * (1 - p * p * X * X)
    Lb = [base]                         # primitive forms, conductor exponent 0, 1, ..., bb + a
    for _ in range(bb + a):
        Lb.append(sp.expand(p ** 3 * X ** 2 * Lb[-1] + sub))
    L = Lb[bb]
    for i in range(1, a + 1):           # content: L(p^i T0) = p^2 X L(p^{i-1} T0) + L(prim, bb + i)
        L = sp.expand(p * p * X * L + Lb[bb + i])
    return sp.expand(L), chi, bb, a


def kaufholdF(p, a, b, chi):
    return sp.expand(sum((p * p * X) ** i * (sum((p ** 3 * X ** 2) ** j for j in range(b - i + 1))
                                             - chi * p * X * sum((p ** 3 * X ** 2) ** j for j in range(b - i)))
                         for i in range(a + 1)))


count = 0
for p, J in ((3, 4), (5, 3)):
    for T in [(1, 0, 1), (1, 1, 1), (1, 0, p), (p, 1, p), (p, 0, p), (1, 0, p * p), (p, 0, p * p), (p * p, 0, p),
              (p, p, p), (2, 1, 2), (1, 1, 2 * p), (p, 1, 1), (3 * p, p, 2 * p), (1, 2, 1 + p * p)]:
        n, r, m = T
        if 4 * n * m - r * r == 0:
            continue
        L, chi, bb, a = moves(T, p)
        assert sp.expand(trunc(L, J) - Lpoly(T, p, J)) == 0, (p, T)
        F = kaufholdF(p, a, bb + a, chi)       # Kaufhold's beta = v_p(f) of T itself = bb + a
        good = sp.cancel((1 - X) * (1 - p * p * X * X) / (1 - chi * p * X))
        assert sp.expand(sp.expand(good * F) - L) == 0, (p, T, L)
        count += 1
print(f"K3 the moves from the good and ramified factors give L_p(T, X) = brute force = Kaufhold "
      f"({count} pairs, p = 3, 5)  [ok]")

# K4: Cohen's recursion at X = p^{-k}
for p in (2, 3, 5, 7):
    for chi in (-1, 0, 1):
        for k in (4, 6, 8, 12):
            sig = lambda e: sum(sp.Integer(p) ** ((2 * k - 3) * i) for i in range(e + 1)) if e >= 0 else 0
            G = [sp.Integer(1)]
            for b in range(5):
                G.append(sp.expand((1 - chi * p * X) + p ** 3 * X ** 2 * G[-1]))
            for b in range(6):
                cb = sig(b) - chi * sp.Integer(p) ** (k - 2) * sig(b - 1)
                assert sp.simplify(G[b].subs(X, sp.Rational(1, p ** k)) - sp.Integer(p) ** ((3 - 2 * k) * b) * cb) == 0
print("K4 the sublattice move at X = p^{-k} is the conductor recursion of Cohen's H(k - 1, N)  [ok]")


# K5: the root count
def NQ(T, q):
    n, r, m = T
    return sum(1 for t in range(q) if (n * t * t + r * t + m) % q == 0)


def rho(D, q):
    return sum(1 for z in range(q) if (z * z - D) % q == 0)


count = 0
for p, J in ((2, 7), (3, 4), (5, 3)):
    for T in [(1, 0, 1), (1, 1, 1), (1, 0, p), (1, 1, p), (3, 1, 5), (1, 0, -1), (5, 3, 7), (1, 2, 2), (3, 2, 4),
              (1, 0, 8), (1, 4, 12), (3, 0, 0), (2, p, p * p), (1, 0, p ** 3)]:
        if T[0] % p == 0:
            continue
        n, r, m = T
        L = Lpoly(T, p, J)
        R = trunc((1 - X) * (1 - p * X) * sum(NQ(T, p ** K) * (p * X) ** K for K in range(J + 1)), J)
        assert sp.expand(L - R) == 0, (p, T)
        if p != 2:
            assert all(NQ(T, p ** K) == rho(r * r - 4 * n * m, p ** K) for K in range(J + 1))
        count += 1
print(f"K5 L_p(T, X) = (1 - X)(1 - pX) sum_K N_T(p^K)(pX)^K, N_T = roots of nt^2 + rt + m "
      f"({count} pairs, p = 2, 3, 5)  [ok]")
