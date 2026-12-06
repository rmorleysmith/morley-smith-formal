#!/usr/bin/env python3
"""S56: the rungs at rho are multiplicative on coprime norms (checks for
tau-track/TauTrack/LatticeLadder/AtRhoMultiplicative.lean and LatticeLadder/Multiplicative.lean).

heckeFibre N = {(A, B) : A^2 + 27 B^2 = 4N, A = 2 (mod 3)};  alpha = (A + 3B sqrt(-3))/2
           = a + b*w  with  a = (A + 3B)/2, b = 3B  (w = omega, w^2 = -1 - w).
rung j N  = sum over the fibre of alpha^j + conj(alpha)^j   (integer recurrence tr).

Checks, exact integers:
 (PRIM) the fibre is the set of a + b w of norm N with a = 1, b = 0 (mod 3) ("primary", = 1 mod 3);
        inverse map (A, B) = (2a - b, b/3);
 (UNIT) the only primary element of norm 1 is 1; an element of norm prime to 3 has exactly one
        primary associate among its six unit multiples;
 (CAST) rung j N = 2 c_j(N), c_j(N) = sum of alpha^j over the fibre (an integer);
 (MUL)  c_j(MN) = c_j(M) c_j(N) for coprime M, N, and the product map on fibres is a bijection;
 (PP)   c_j(3^e) = 0; inert p = 2 (mod 3): c_j(p^{2e}) = (-p)^{ej}, odd powers 0;
        split p = 1 (mod 3): fibre of p^e has e + 1 points, c_j(p^{e+2}) = c_j(p) c_j(p^{e+1}) - p^j c_j(p^e);
 (H27)  j = 1: with c(N) = c_1(N) (the coefficients of eta(3z)^2 eta(9z)^2): multiplicative, and
        c(p^{e+2}) = c(p) c(p^{e+1}) - p c(p^e) for every prime p != 3; compared with the eta product.
"""
from math import gcd, isqrt

def mul(x, y):                       # (a + b w)(c + d w), w^2 = -1 - w
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x):                         # conj(w) = w^2 = -1 - w
    a, b = x
    return (a - b, -b)
def norm(x):
    a, b = x
    return a * a - a * b + b * b
def power(x, j):
    r = (1, 0)
    for _ in range(j):
        r = mul(r, x)
    return r
def primary(x):
    return x[0] % 3 == 1 and x[1] % 3 == 0
UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]

def hecke_fibre(N):
    out = []
    Bmax = isqrt(4 * N // 27) + 1
    for B in range(-Bmax, Bmax + 1):
        r = 4 * N - 27 * B * B
        if r < 0:
            continue
        A = isqrt(r)
        if A * A != r:
            continue
        for s in ({A, -A}):
            if s % 3 == 2:
                out.append((s, B))
    return out

def prim_fibre(N):
    out = []
    m = isqrt(4 * N // 3) + 2
    for b in range(-m, m + 1):
        for a in range(-m, m + 1):
            if norm((a, b)) == N and primary((a, b)):
                out.append((a, b))
    return out

def tr(k, A, N):
    t0, t1 = 2, A
    if k == 0:
        return t0
    for _ in range(k - 1):
        t0, t1 = t1, A * t1 - N * t0
    return t1

LIM = 400
fib = {}
for N in range(1, LIM):
    H = hecke_fibre(N)
    P = prim_fibre(N)
    img = sorted(((A + 3 * B) // 2, 3 * B) for (A, B) in H)
    assert all((A + 3 * B) % 2 == 0 for (A, B) in H)
    assert img == sorted(P), N                                              # (PRIM)
    assert sorted((2 * a - b, b // 3) for (a, b) in P) == sorted(H), N
    fib[N] = P
print("(PRIM) ok")

assert [u for u in UNITS if primary(u)] == [(1, 0)]
for a in range(-9, 10):
    for b in range(-9, 10):
        n = norm((a, b))
        if n % 3 != 0:
            assert sum(primary(mul(u, (a, b))) for u in UNITS) == 1          # (UNIT)
        if primary((a, b)):
            assert n % 3 == 1
print("(UNIT) ok")

def c(j, N):
    s = (0, 0)
    for x in fib[N]:
        y = power(x, j)
        s = (s[0] + y[0], s[1] + y[1])
    assert s[1] == 0
    return s[0]

for N in range(1, LIM):
    for j in range(0, 9):
        r = sum(tr(j, A, N) for (A, B) in hecke_fibre(N))
        assert r == 2 * c(j, N), (j, N)                                      # (CAST)
print("(CAST) ok")

for M in range(1, 40):
    for N in range(1, LIM // 40):
        if gcd(M, N) == 1 and M * N < LIM:
            prods = sorted(mul(x, y) for x in fib[M] for y in fib[N])
            assert prods == sorted(fib[M * N]), (M, N)
            for j in range(0, 9):
                assert c(j, M * N) == c(j, M) * c(j, N)                      # (MUL)
print("(MUL) ok")

def fibre_big(N):
    return prim_fibre(N)
def cbig(j, P):
    s = (0, 0)
    for x in P:
        y = power(x, j)
        s = (s[0] + y[0], s[1] + y[1])
    assert s[1] == 0
    return s[0]

for e in range(1, 6):
    assert fibre_big(3 ** e) == []
for p in (2, 5, 11):
    for e in range(0, 4):
        if p ** (2 * e + 1) < 20000:
            assert fibre_big(p ** (2 * e + 1)) == []
        if p ** (2 * e) < 20000:
            P = fibre_big(p ** (2 * e))
            assert P == [((-p) ** e, 0)], (p, e, P)
            for j in range(0, 7):
                assert cbig(j, P) == (-p) ** (e * j)
for p in (7, 13, 19, 31):
    cs = {}
    for e in range(0, 4):
        P = fibre_big(p ** e)
        assert len(P) == e + 1
        for j in range(0, 7):
            cs[(j, e)] = cbig(j, P)
    for j in range(0, 7):
        for e in range(0, 2):
            assert cs[(j, e + 2)] == cs[(j, 1)] * cs[(j, e + 1)] - p ** j * cs[(j, e)]   # (PP)
print("(PP) ok")

# (H27) against the eta product q prod (1 - q^{3n})^2 (1 - q^{9n})^2
T = LIM
ser = [0] * T
ser[1] = 1
for n in range(1, T):
    for m in (3 * n, 3 * n, 9 * n, 9 * n):
        if m < T:
            for i in range(T - 1, m - 1, -1):
                ser[i] -= ser[i - m]
for N in range(1, T):
    assert ser[N] == c(1, N), N
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
for m in range(1, T):
    for n in range(1, T // m + 1):
        if m * n < T and gcd(m, n) == 1:
            assert ser[m * n] == ser[m] * ser[n]
for p in range(2, 20):
    if is_prime(p) and p != 3:
        e = 0
        while p ** (e + 2) < T:
            assert ser[p ** (e + 2)] == ser[p] * ser[p ** (e + 1)] - p * ser[p ** e], (p, e)
            e += 1
print("(H27) ok")
print("s56_multiplicative_rho: all checks pass")
