#!/usr/bin/env python3
"""S56: multiplicativity of the rungs at i on coprime norms, from the lattice.

gaussFibre N = {(m, k) : m^2 + 4k^2 = N, m = 2k - 1 (mod 4)},  alpha = -m + 2k i,
rung4 j N = sum over the fibre of (alpha^j + conj(alpha)^j).

Checks (exact integers):
 (PRIM) the fibre is the set of alpha of norm N with alpha = 1 (mod 2 + 2i);
 (MUL)  2 * rung4 j (M N) = rung4 j M * rung4 j N for coprime M, N, j = 0..8;
 (BIJ)  multiplication fibre(M) x fibre(N) -> fibre(MN) is a bijection for coprime M, N;
 (PP)   c_j(p^{e+1}) = c_j(p) c_j(p^e) - p^j c_j(p^{e-1}) at split primes, c_j = rung4 j / 2;
 (IN)   inert primes: c_j(p^{2e}) = (-p)^{j e} ... recorded as found; c_j(2^e) = 0 for e >= 1.
"""
from math import gcd, isqrt

def gmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def gpow(a, j):
    r = (1, 0)
    for _ in range(j): r = gmul(r, a)
    return r

def fibre(N):
    out = []
    for m in range(-isqrt(N), isqrt(N) + 1):
        r = N - m*m
        if r < 0 or r % 4: continue
        k = isqrt(r // 4)
        if 4*k*k != r: continue
        for kk in ({k, -k}):
            if (m + 1 - 2*kk) % 4 == 0: out.append((-m, 2*kk))
    return sorted(set(out))

def primary(a):  # a - 1 in (2 + 2i): both coordinates of (a-1)/(2+2i) integral
    x, y = a[0] - 1, a[1]
    return (x + y) % 4 == 0 and (y - x) % 4 == 0

def all_norm(N):
    return [(x, y) for x in range(-isqrt(N), isqrt(N)+1) for y in range(-isqrt(N), isqrt(N)+1) if x*x + y*y == N]

def c(j, N):
    s = (0, 0)
    for a in fibre(N):
        p = gpow(a, j); s = (s[0] + p[0], s[1] + p[1])
    assert s[1] == 0
    return s[0]

def rung4(j, N): return 2 * c(j, N)

B = 260
for N in range(0, B):
    assert fibre(N) == sorted(a for a in all_norm(N) if primary(a)), N
print("(PRIM) ok")
for M in range(1, 60):
    for N in range(1, 60):
        if gcd(M, N) != 1: continue
        fm, fn, fmn = fibre(M), fibre(N), fibre(M*N)
        prods = [gmul(a, b) for a in fm for b in fn]
        assert sorted(prods) == fmn and len(set(prods)) == len(prods), (M, N)
        for j in range(0, 9):
            assert 2 * rung4(j, M*N) == rung4(j, M) * rung4(j, N), (j, M, N)
print("(BIJ) ok\n(MUL) ok")
for p in (5, 13, 17, 29):
    for j in range(0, 7):
        for e in range(1, 4):
            assert c(j, p**(e+1)) == c(j, p)*c(j, p**e) - p**j * c(j, p**(e-1)), (p, j, e)
print("(PP) ok")
for p in (3, 7, 11):
    for j in range(0, 7):
        for e in range(0, 3):
            if p**(2*e+1) < 3000: assert c(j, p**(2*e+1)) == 0
            if p**(2*e) < 3000: assert c(j, p**(2*e)) == (-p)**(j*e), (p, j, e)
for e in range(1, 9):
    for j in range(0, 5): assert c(j, 2**e) == 0
print("(IN) ok: c_j(p^{2e}) = (-p)^{je}, c_j(p^{2e+1}) = 0 at inert p; c_j(2^e) = 0")
print("s56_multiplicative: all checks pass")
